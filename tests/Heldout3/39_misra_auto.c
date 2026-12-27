/*****************************************************************************
 * Module      : WinLift
 * Description : Driver door window lifter with anti-pinch, central locking
 *               input and a diagnostic fault memory.
 * Cycle       : 10 ms, WinLift_MainFunction()
 * Rules       : no dynamic memory, no recursion, one return per function,
 *               all switch statements with default, no implicit conversions
 *****************************************************************************/
#include <stdint.h>
#include <stdbool.h>

/* ------------------------------------------------------------------ types */

typedef uint8_t  uint8;
typedef uint16_t uint16;
typedef uint32_t uint32;
typedef int16_t  sint16;

typedef uint8 Std_ReturnType;
#define E_OK        ((Std_ReturnType)0x00U)
#define E_NOT_OK    ((Std_ReturnType)0x01U)

typedef enum
{
    WINLIFT_STATE_INIT = 0,
    WINLIFT_STATE_IDLE,
    WINLIFT_STATE_UP,
    WINLIFT_STATE_DOWN,
    WINLIFT_STATE_REVERSE,
    WINLIFT_STATE_FAULT
} WinLift_StateType;

typedef enum
{
    WINLIFT_REQ_NONE = 0,
    WINLIFT_REQ_UP,
    WINLIFT_REQ_DOWN,
    WINLIFT_REQ_AUTO_UP
} WinLift_RequestType;

typedef struct
{
    sint16 CurrentLimit_mA;
    sint16 PinchDelta_mA;
    uint16 InrushTime_ms;
    uint16 ReverseTicks;
    uint16 PositionClosed;
    uint8  DebounceCycles;
} WinLift_ConfigType;

typedef struct
{
    uint8  Switch;              /* raw switch code */
    sint16 Current_mA;
    uint16 Position;            /* 0 is open */
    uint16 Battery_mV;
} WinLift_InputType;

/* ------------------------------------------------------------ fault memory */

#define DEM_NUM_EVENTS              4U
#define DEM_EVENT_OVERCURRENT       0U
#define DEM_EVENT_UNDERVOLTAGE      1U
#define DEM_EVENT_SWITCH_INVALID    2U
#define DEM_EVENT_PINCH             3U

#define DEM_STATUS_TEST_FAILED      ((uint8)0x01U)
#define DEM_STATUS_CONFIRMED        ((uint8)0x08U)

typedef struct
{
    uint8  Status;
    uint8  Counter;
    uint16 Occurrences;
} Dem_EventType;

static Dem_EventType Dem_Events[DEM_NUM_EVENTS];

static const uint8 Dem_Threshold[DEM_NUM_EVENTS] = { 3U, 10U, 5U, 1U };

static Std_ReturnType Dem_ReportEvent(uint8 EventId, bool Failed)
{
    Std_ReturnType RetVal = E_NOT_OK;

    if (EventId < DEM_NUM_EVENTS)
    {
        Dem_EventType * const EventPtr = &Dem_Events[EventId];

        if (Failed == true)
        {
            if (EventPtr->Counter < Dem_Threshold[EventId])
            {
                EventPtr->Counter++;
            }
            if ((EventPtr->Counter == Dem_Threshold[EventId]) &&
                ((EventPtr->Status & DEM_STATUS_TEST_FAILED) == 0U))
            {
                EventPtr->Status |= (uint8)(DEM_STATUS_TEST_FAILED | DEM_STATUS_CONFIRMED);
                EventPtr->Occurrences++;
            }
        }
        else
        {
            if (EventPtr->Counter > 0U)
            {
                EventPtr->Counter--;
            }
            if (EventPtr->Counter == 0U)
            {
                EventPtr->Status &= (uint8)(~DEM_STATUS_TEST_FAILED & 0xFFU);
            }
        }
        RetVal = E_OK;
    }
    return RetVal;
}

static bool Dem_IsFailed(uint8 EventId)
{
    bool Result = false;

    if (EventId < DEM_NUM_EVENTS)
    {
        Result = ((Dem_Events[EventId].Status & DEM_STATUS_TEST_FAILED) != 0U);
    }
    return Result;
}

/* ----------------------------------------------------------- module globals */

#define WINLIFT_CYCLE_MS            10U
#define WINLIFT_MIN_BATTERY_MV      9000U
#define WINLIFT_DUTY_FULL           100
#define WINLIFT_DUTY_SOFT           40

static const WinLift_ConfigType WinLift_Config =
{
    .CurrentLimit_mA = 15000,
    .PinchDelta_mA   = 2500,
    .InrushTime_ms   = 100U,
    .ReverseTicks    = 30U,
    .PositionClosed  = 400U,
    .DebounceCycles  = 3U
};

static WinLift_StateType   WinLift_State = WINLIFT_STATE_INIT;
static WinLift_RequestType WinLift_Request = WINLIFT_REQ_NONE;
static WinLift_RequestType WinLift_LastRaw = WINLIFT_REQ_NONE;
static uint8               WinLift_DebounceCnt = 0U;
static uint16              WinLift_Timer_ms = 0U;
static uint16              WinLift_ReverseStart = 0U;
static sint16              WinLift_CurrentAvg = 0;
static sint16              WinLift_Duty = 0;       /* percent, up is positive */

/* --------------------------------------------------------- local functions */

static WinLift_RequestType WinLift_DecodeSwitch(uint8 Raw)
{
    WinLift_RequestType Request;
    bool Invalid = false;

    switch (Raw)
    {
        case 0x00U:
            Request = WINLIFT_REQ_NONE;
            break;
        case 0x01U:
            Request = WINLIFT_REQ_UP;
            break;
        case 0x02U:
            Request = WINLIFT_REQ_DOWN;
            break;
        case 0x05U:
            Request = WINLIFT_REQ_AUTO_UP;
            break;
        default:
            Request = WINLIFT_REQ_NONE;
            Invalid = true;
            break;
    }
    (void)Dem_ReportEvent(DEM_EVENT_SWITCH_INVALID, Invalid);
    return Request;
}

static void WinLift_Debounce(WinLift_RequestType Raw)
{
    if (Raw != WinLift_LastRaw)
    {
        WinLift_LastRaw = Raw;
        WinLift_DebounceCnt = 0U;
    }
    else if (WinLift_DebounceCnt < WinLift_Config.DebounceCycles)
    {
        WinLift_DebounceCnt++;
        if (WinLift_DebounceCnt == WinLift_Config.DebounceCycles)
        {
            WinLift_Request = Raw;
        }
    }
    else
    {
        /* stable, nothing to do */
    }
}

static void WinLift_EnterState(WinLift_StateType NewState)
{
    WinLift_State = NewState;
    WinLift_Timer_ms = 0U;
    WinLift_CurrentAvg = 0;
}

/* the average follows slowly, a pinch is a fast rise above it */
static bool WinLift_DetectPinch(sint16 Current_mA)
{
    bool Pinch = false;

    if (WinLift_Timer_ms < WinLift_Config.InrushTime_ms)
    {
        WinLift_CurrentAvg = Current_mA;
    }
    else
    {
        const sint16 Delta = (sint16)(Current_mA - WinLift_CurrentAvg);

        if (Delta > WinLift_Config.PinchDelta_mA)
        {
            Pinch = true;
        }
        WinLift_CurrentAvg = (sint16)(WinLift_CurrentAvg + (Delta / 16));
    }
    return Pinch;
}

/* ------------------------------------------------------------ main function */

static void WinLift_MainFunction(const WinLift_InputType * const InputPtr)
{
    bool AnyFault;

    WinLift_Debounce(WinLift_DecodeSwitch(InputPtr->Switch));
    (void)Dem_ReportEvent(DEM_EVENT_OVERCURRENT,
                          (InputPtr->Current_mA > WinLift_Config.CurrentLimit_mA));
    (void)Dem_ReportEvent(DEM_EVENT_UNDERVOLTAGE,
                          (InputPtr->Battery_mV < WINLIFT_MIN_BATTERY_MV));

    AnyFault = (Dem_IsFailed(DEM_EVENT_OVERCURRENT) || Dem_IsFailed(DEM_EVENT_UNDERVOLTAGE));
    if ((AnyFault == true) && (WinLift_State != WINLIFT_STATE_FAULT))
    {
        WinLift_EnterState(WINLIFT_STATE_FAULT);
    }

    if (WinLift_Timer_ms <= (uint16)(UINT16_MAX - WINLIFT_CYCLE_MS))
    {
        WinLift_Timer_ms = (uint16)(WinLift_Timer_ms + WINLIFT_CYCLE_MS);
    }

    switch (WinLift_State)
    {
        case WINLIFT_STATE_INIT:
            WinLift_Duty = 0;
            WinLift_EnterState(WINLIFT_STATE_IDLE);
            break;

        case WINLIFT_STATE_IDLE:
            WinLift_Duty = 0;
            (void)Dem_ReportEvent(DEM_EVENT_PINCH, false);
            if (((WinLift_Request == WINLIFT_REQ_UP) || (WinLift_Request == WINLIFT_REQ_AUTO_UP)) &&
                (InputPtr->Position < WinLift_Config.PositionClosed))
            {
                WinLift_EnterState(WINLIFT_STATE_UP);
            }
            else if ((WinLift_Request == WINLIFT_REQ_DOWN) && (InputPtr->Position > 0U))
            {
                WinLift_EnterState(WINLIFT_STATE_DOWN);
            }
            else
            {
                /* stay */
            }
            break;

        case WINLIFT_STATE_UP:
            /* slow down over the last ten percent */
            WinLift_Duty = (InputPtr->Position > 360U) ? (sint16)WINLIFT_DUTY_SOFT
                                                       : (sint16)WINLIFT_DUTY_FULL;
            if (WinLift_DetectPinch(InputPtr->Current_mA) == true)
            {
                (void)Dem_ReportEvent(DEM_EVENT_PINCH, true);
                WinLift_ReverseStart = InputPtr->Position;
                WinLift_EnterState(WINLIFT_STATE_REVERSE);
            }
            else if ((InputPtr->Position >= WinLift_Config.PositionClosed) ||
                     (WinLift_Request == WINLIFT_REQ_NONE) ||
                     (WinLift_Request == WINLIFT_REQ_DOWN))
            {
                WinLift_EnterState(WINLIFT_STATE_IDLE);
            }
            else
            {
                /* keep moving */
            }
            break;

        case WINLIFT_STATE_DOWN:
            WinLift_Duty = (sint16)(-WINLIFT_DUTY_FULL);
            if ((InputPtr->Position == 0U) || (WinLift_Request != WINLIFT_REQ_DOWN))
            {
                WinLift_EnterState(WINLIFT_STATE_IDLE);
            }
            break;

        case WINLIFT_STATE_REVERSE:
            WinLift_Duty = (sint16)(-WINLIFT_DUTY_FULL);
            if ((InputPtr->Position == 0U) ||
                ((uint16)(WinLift_ReverseStart - InputPtr->Position) >= WinLift_Config.ReverseTicks))
            {
                WinLift_Duty = 0;
                if (WinLift_Request == WINLIFT_REQ_NONE)    /* switch released */
                {
                    WinLift_EnterState(WINLIFT_STATE_IDLE);
                }
            }
            break;

        case WINLIFT_STATE_FAULT:
            WinLift_Duty = 0;
            if (AnyFault == false)
            {
                WinLift_EnterState(WINLIFT_STATE_IDLE);
            }
            break;

        default:
            WinLift_Duty = 0;
            WinLift_EnterState(WINLIFT_STATE_INIT);
            break;
    }
}

/* ------------------------------------------------ plant model and sequence */

typedef struct
{
    uint16 Cycles;
    uint8  Switch;
    uint16 ObstacleAt;          /* 0 is none */
    uint16 Battery_mV;
    WinLift_StateType ExpectedState;
} Sim_StepType;

static const Sim_StepType Sim_Steps[] =
{
    {  10U, 0x00U,   0U, 12500U, WINLIFT_STATE_IDLE    },
    {  60U, 0x01U,   0U, 12500U, WINLIFT_STATE_UP      },
    {  10U, 0x00U,   0U, 12500U, WINLIFT_STATE_IDLE    },
    {  80U, 0x05U, 250U, 12500U, WINLIFT_STATE_REVERSE },   /* a hand */
    {  10U, 0x00U,   0U, 12500U, WINLIFT_STATE_IDLE    },
    { 200U, 0x05U,   0U, 12500U, WINLIFT_STATE_IDLE    },   /* closed */
    {  20U, 0x07U,   0U, 12500U, WINLIFT_STATE_IDLE    },   /* invalid code */
    {  25U, 0x02U,   0U, 12500U, WINLIFT_STATE_DOWN    },
    {  15U, 0x02U,   0U,  7800U, WINLIFT_STATE_FAULT   },   /* engine start */
    {  40U, 0x02U,   0U, 12500U, WINLIFT_STATE_DOWN    },
    { 150U, 0x02U,   0U, 12500U, WINLIFT_STATE_IDLE    }    /* open */
};

static uint32 Sim_Checksum = 0U;

static uint8 Sim_Run(void)
{
    const uint8 NumSteps = (uint8)(sizeof(Sim_Steps) / sizeof(Sim_Steps[0]));
    uint8 FailedStep = 0U;
    sint16 Position_x10 = 0;
    uint8 StepIdx;

    for (StepIdx = 0U; (StepIdx < NumSteps) && (FailedStep == 0U); StepIdx++)
    {
        const Sim_StepType * const StepPtr = &Sim_Steps[StepIdx];
        uint16 Cycle;

        for (Cycle = 0U; Cycle < StepPtr->Cycles; Cycle++)
        {
            WinLift_InputType Input;

            Input.Switch = StepPtr->Switch;
            Input.Battery_mV = StepPtr->Battery_mV;
            Input.Position = (uint16)(Position_x10 / 10);
            Input.Current_mA = (WinLift_Duty == 0) ? (sint16)0
                             : (sint16)(3000 + (sint16)((Cycle % 7U) * 40U));
            if ((StepPtr->ObstacleAt != 0U) && (WinLift_Duty > 0) &&
                (Input.Position >= StepPtr->ObstacleAt))
            {
                Input.Current_mA = 9000;
            }

            WinLift_MainFunction(&Input);

            Position_x10 = (sint16)(Position_x10 + (WinLift_Duty / 4));
            if (Position_x10 < 0)
            {
                Position_x10 = 0;
            }
            if (Position_x10 > 4005)
            {
                Position_x10 = 4005;
            }
            Sim_Checksum = (Sim_Checksum * 31U) + (uint32)(uint16)Position_x10 + (uint32)WinLift_State;
        }
        if (WinLift_State != StepPtr->ExpectedState)
        {
            FailedStep = (uint8)(StepIdx + 1U);
        }
    }
    return FailedStep;
}

int main(void)
{
    int Result = (int)Sim_Run();

    if (Result == 0)
    {
        uint8 EventId;

        for (EventId = 0U; EventId < DEM_NUM_EVENTS; EventId++)
        {
            Sim_Checksum = (Sim_Checksum * 31U) + Dem_Events[EventId].Status +
                           ((uint32)Dem_Events[EventId].Occurrences * 16U);
        }
        Result = (int)(uint8)((Sim_Checksum >> 16U) & 0x7FU) + 100;
    }
    return Result;
}
