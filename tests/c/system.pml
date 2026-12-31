// Definitions that depend on the system: the other ones are only parsed.
include lib.bool

#if windows
val name : {} ⇒ {} = fun _ { print "windows\n" }
#elif macos || freebsd
val name : {} ⇒ {} = fun _ { print "bsd\n" }
#else
val name : {} ⇒ {} = fun _ { print "linux\n" }
#endif

#if ¬ (windows || unix)
val wrong : bool = not_defined
#endif

#if x86_64 && ¬ aarch64
val processor : {} ⇒ {} = fun _ { print "x86_64\n" }
#endif
#if aarch64
val processor : {} ⇒ {} = fun _ { print "aarch64\n" }
#endif

val main : {} = print "ok\n"
