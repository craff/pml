# Writes the fonts of lib/fonts: some letters of DejaVu, without what lib/font.pml does not read. It needs the module fonttools.
# The argument is the directory of the fonts.
import io, os, sys
from fontTools import subset

ranges = [(0x20, 0x7e), (0xa0, 0x17f), (0x218, 0x21b), (0x391, 0x3c9), (0x410, 0x44f), (0x2010, 0x2022)]
others = "…‹›€←↑→↓↔⇐⇑⇒⇓⇔⇏↛↦∀∂∃∅∇∈∉∋∏∑−∓∗∘√∞∧∨∩∪∫∼≃≈≠≡≤≥⊂⊃⊆⊇⊕⊗⊢⊤⊥⊨⟦⟧⟨⟩ℕℤℚℝℂꜝ■□▲▶▼◀●○✓✗✂λμ₀₁₂₃₄₅₆₇₈₉ₙ⁰¹²³⁴⁵⁶⁷⁸⁹ᶠᵢ"
wanted = [c for a, b in ranges for c in range(a, b + 1)] + [ord(c) for c in others]
names = { "sans": "DejaVuSans", "sans_bold": "DejaVuSans-Bold", "sans_slanted": "DejaVuSans-Oblique"
        , "sans_bold_slanted": "DejaVuSans-BoldOblique", "mono": "DejaVuSansMono", "mono_bold": "DejaVuSansMono-Bold"
        , "mono_slanted": "DejaVuSansMono-Oblique" }

def char(c): return chr(c) if 32 <= c < 127 and c not in (34, 92) else "\\x%02x" % c

for name, file in names.items():
    o = subset.Options(); o.hinting = False; o.layout_features = []; o.name_IDs = []; o.notdef_outline = True
    font = subset.load_font(os.path.join(sys.argv[1], file + ".ttf"), o)
    for t in list(font.keys()):
        if t not in ("GlyphOrder", "head", "hhea", "maxp", "hmtx", "cmap", "loca", "glyf"): del font[t]
    font["cmap"].tables = [t for t in font["cmap"].tables if t.format == 4][:1]
    s = subset.Subsetter(o); s.populate(unicodes=wanted); s.subset(font); b = io.BytesIO(); font.save(b); b = b.getvalue()
    lines = []; line = ""
    with open("lib/fonts/%s.pml" % name, "w") as f:
        f.write("// Some letters of the font %s, written by tools/font.py. its licence is in lib/fonts/LICENCE.\n" % file)
        f.write('include lib.string\nval close %s : str = "%s"\n' % (name, "".join(map(char, b))))
    print(name, len(b), len(font["cmap"].tables[0].cmap))
