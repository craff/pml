#!/usr/bin/env python3
"""Compute again the positions in RELIRE.md.

An entry has a line with a comment, that gives the text of the first and of the last line:
  <!-- src/kernel/equiv.ml | let rec first line | last line -->
The line after it is replaced by a link to the lines of the file."""
import os, re, sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
path = os.path.join(root, "RELIRE.md")
url = "https://github.com/craff/pml/blob/latest/"

def position(name, first, last):
    with open(os.path.join(root, name)) as f:
        lines = [l.strip() for l in f]
    starts = [i for i, l in enumerate(lines) if l == first]
    if len(starts) != 1:
        return None
    ends = [i for i in range(starts[0], len(lines)) if lines[i] == last]
    return (starts[0] + 1, ends[0] + 1) if ends else None

lost = 0
out = []
lines = open(path).read().split("\n")
i = 0
while i < len(lines):
    out.append(lines[i])
    m = re.fullmatch(r"<!-- (\S+) \| (.*?) \| (.*?) -->", lines[i])
    if m:
        try:
            p = position(*m.groups())
        except OSError:
            p = None
        if p:
            out.append("[`%s`, lines %d to %d](%s%s#L%d-L%d)" % (m[1], *p, url, m[1], *p))
        else:
            lost += 1
            out.append("**Position lost**: `%s`" % m[1])
        i += 1
    i += 1
open(path, "w").write("\n".join(out))
if lost:
    sys.exit("RELIRE.md: %d lost positions" % lost)
