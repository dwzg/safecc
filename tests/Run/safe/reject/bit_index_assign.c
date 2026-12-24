/* The index of the element whose bit-field is assigned is an assignment to
   another bit-field: the elaborator keeps the address in a temporary object, and
   the profile takes no such pointer that an expression assigns. */
struct t { unsigned n : 12; };
static struct t v[4];
int main(void)
{
	v[v[1].n = 2].n = 300;
	return v[2].n == 300;
}
