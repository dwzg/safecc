/* The index of the element whose bit-field is assigned has a side effect: the
   elaborator keeps the address, and the profile takes no pointer that an
   expression assigns. */
struct t { unsigned n : 12; };
static struct t v[4];
int main(void)
{
	int i = 1;
	v[i++].n = 300;
	return v[1].n + i;
}
