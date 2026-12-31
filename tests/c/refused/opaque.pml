// ERROR: not the same type in PML and in C
extern "stdio.h" type file = "FILE *"
extern "stdio.h" type name = "char *"
extern "stdio.h" val tmpfile : {} ⇒ꜝ file
extern "stdio.h" val f : file ⇒ꜝ name = tmpnam
val main : {} = let r = f (tmpfile {}); {}
