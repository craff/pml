# The same test on Windows and macOS: opens examples/window.pml, and clicks on the red ball, which must become smaller.
# It needs the module pyautogui of python. The argument is the compiled program. The pictures stay in the current directory.
import os, subprocess, sys, time
import pyautogui

pyautogui.FAILSAFE = False

def red(name):
    im = pyautogui.screenshot(); im.save(name); im = im.convert("RGB"); px = im.load(); k = im.width / pyautogui.size()[0]
    l = [(x, y) for y in range(0, im.height, 2) for x in range(0, im.width, 2) if px[x, y][0] > 120 and max(px[x, y][1:]) < 90]
    n = max(1, len(l)); return len(l), sum(x for x, _ in l) / n / k, sum(y for _, y in l) / n / k

def wait(f, what):
    for _ in range(40):
        r = f()
        if r: return r
        if p.poll() is not None: break
        time.sleep(.5)
    print("nothing:", what, "program:", p.poll(), red("after.png")); p.kill(); sys.exit(1)

before = red("nothing.png")[0]
p = subprocess.Popen([os.path.abspath(sys.argv[1])])
wait(lambda: red("before.png")[0] > before + 1000, "the first picture")
time.sleep(1); n, x, y = red("before.png"); print("red", n, x, y)
pyautogui.click(x, y)
wait(lambda: red("after.png")[0] < n - 500, "the click")
print("ok", red("after.png")); p.kill()
