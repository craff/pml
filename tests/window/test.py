# Opens examples/window.pml on X11, and on Wayland with weston in a window of X11; clicks on the red ball, which must become
# smaller, then on X11 on the button, which gives the first size again, and closes the window. It needs Xvfb, weston, import (imagemagick), and the modules xlib and PIL of python.
# The argument is the compiled program.
import os, subprocess, sys, tempfile, time
from PIL import Image
from Xlib import X, display
from Xlib.ext import xtest
from Xlib.protocol import event

program = os.path.abspath(sys.argv[1]); where = tempfile.mkdtemp(); env = dict(os.environ, DISPLAY=":78", XDG_RUNTIME_DIR=where)
env.pop("WAYLAND_DISPLAY", None)

def red(name):
    path = os.path.join(where, name); subprocess.run(["import", "-window", "root", path], env=env, check=True)
    im = Image.open(path).convert("RGB"); px = im.load()
    l = [(x, y) for y in range(0, im.height, 2) for x in range(0, im.width, 2) if px[x, y][0] > 120 and max(px[x, y][1:]) < 90]
    return len(l), sum(x for x, _ in l) // max(1, len(l)), sum(y for _, y in l) // max(1, len(l))

def wait(f, what):
    for _ in range(100):
        r = f()
        if r: return r
        time.sleep(.1)
    sys.exit("nothing after 10 seconds: " + what)

def try_one(wayland):
    l = [subprocess.Popen(["Xvfb", ":78", "-screen", "0", "1000x800x24"], stderr=subprocess.DEVNULL)]
    try:
        time.sleep(2); e = env
        if wayland:
            l.append(subprocess.Popen(["weston", "--backend=x11", "--renderer=pixman", "--width=1000", "--height=800", "--socket=test",
                                       "--idle-time=0"], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
            wait(lambda: os.path.exists(os.path.join(where, "test")), "weston"); time.sleep(1); e = dict(env, WAYLAND_DISPLAY="test")
        p = subprocess.Popen([program], env=e); l.append(p)
        wait(lambda: red("a.png")[0] > 1000, "the first picture"); time.sleep(1); n, x, y = red("a.png")
        d = display.Display(":78"); xtest.fake_input(d, X.MotionNotify, x=x, y=y); d.sync(); time.sleep(.3)
        xtest.fake_input(d, X.ButtonPress, 1); xtest.fake_input(d, X.ButtonRelease, 1); d.sync()
        wait(lambda: 1000 < red("b.png")[0] < 0.9 * n, "the click")
        if not wayland:
            xtest.fake_input(d, X.MotionNotify, x=67, y=452); xtest.fake_input(d, X.ButtonPress, 1); d.sync(); time.sleep(.5); red("down.png")
            if red("c.png")[0] > 0.9 * n: sys.exit("the button acts before it is released")
            xtest.fake_input(d, X.ButtonRelease, 1); d.sync(); wait(lambda: red("d.png")[0] > 0.97 * n, "the button")
            w = d.screen().root.query_tree().children[-1]; a = d.intern_atom
            w.send_event(event.ClientMessage(window=w, client_type=a("WM_PROTOCOLS"), data=(32, [a("WM_DELETE_WINDOW"), 0, 0, 0, 0]))); d.sync()
            if p.wait(10): sys.exit("the program ends with an error")
        print("Wayland" if wayland else "X11", "ok")
    finally:
        for p in reversed(l):
            p.terminate(); p.wait()

try_one(False); try_one(True)
