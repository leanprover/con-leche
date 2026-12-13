"""Slice an ndjson export: keep every name/level/expr record, keep only the
declarations in the dependency closure of the given target declarations.
Usage: slice.py IN OUT NAME..."""
import sys, re, json
from array import array

inp, outp, targets = sys.argv[1], sys.argv[2], sys.argv[3:]

CHILD = re.compile(rb'"(?:fn|arg|body|type|value|struct|expr)":(\d+)')
CONST = re.compile(rb'"const":\{"name":(\d+)')
PROJT = re.compile(rb'"typeName":(\d+)')

# expression graph: children (flat) + const names (flat), offsets per expr id
ch_off = array('q'); ch = array('i'); cn_off = array('q'); cn = array('i')
names = {}          # name id -> (pre, str or int)
decl_names = {}     # name id -> decl index
decl_exprs = []     # decl index -> list of expr ids
decl_consts = []    # decl index -> list of name ids referenced directly (ctor/rec names inside blocks are defined, not referenced)
decl_lines = []     # decl index -> byte offset of the line
DECL_KEYS = (b'{"thm"', b'{"def"', b'{"defn"', b'{"axiom"', b'{"opaque"', b'{"quot"', b'{"inductive"')

def add_expr(eid, line):
    while len(ch_off) <= eid:
        ch_off.append(-1); cn_off.append(-1)
    ch_off[eid] = len(ch)
    for m in CHILD.finditer(line): ch.append(int(m.group(1)))
    ch.append(-1)
    cn_off[eid] = len(cn)
    for m in CONST.finditer(line): cn.append(int(m.group(1)))
    for m in PROJT.finditer(line): cn.append(int(m.group(1)))
    cn.append(-1)

with open(inp, 'rb') as f:
    off = 0
    for line in f:
        if line.startswith(b'{"in":'):
            o = json.loads(line); nid = o['in']
            if 'str' in o: names[nid] = (o['str']['pre'], o['str']['str'])
            else: names[nid] = (o['num']['pre'], o['num']['i'])
        elif line.startswith(b'{"il":') or line.startswith(b'{"meta"'):
            pass
        elif line.startswith(DECL_KEYS):
            o = json.loads(line)
            (kind, d), = o.items()
            di = len(decl_lines); decl_lines.append(off)
            exprs, defs = [], []
            def walk(x):
                if isinstance(x, dict):
                    for k, v in x.items():
                        if k in ('type', 'value', 'rhs') and isinstance(v, int): exprs.append(v)
                        elif k == 'name' and isinstance(v, int): defs.append(v)
                        else: walk(v)
                elif isinstance(x, list):
                    for v in x: walk(v)
            walk(d)
            for n in defs: decl_names[n] = di
            decl_exprs.append(exprs)
        else:
            k = line.rfind(b'"ie":')
            if k >= 0:
                m = re.match(rb'"ie":(\d+)', line[k:])
                if m: add_expr(int(m.group(1)), line)
        off += len(line)

def full(nid):
    parts = []
    while nid != 0:
        pre, s = names[nid]; parts.append(str(s)); nid = pre
    return '.'.join(reversed(parts))

want = set(targets)
start = [di for n, di in decl_names.items() if full(n) in want]
print('targets found:', len(start), file=sys.stderr)
keep = set(); stack = list(start); seen_e = bytearray(len(ch_off))
while stack:
    di = stack.pop()
    if di in keep: continue
    keep.add(di)
    es = list(decl_exprs[di])
    while es:
        e = es.pop()
        if e < 0 or e >= len(ch_off) or seen_e[e] or ch_off[e] < 0: continue
        seen_e[e] = 1
        i = ch_off[e]
        while ch[i] != -1: es.append(ch[i]); i += 1
        i = cn_off[e]
        while cn[i] != -1:
            d2 = decl_names.get(cn[i])
            if d2 is not None and d2 not in keep: stack.append(d2)
            i += 1
print('declarations kept:', len(keep), 'of', len(decl_lines), file=sys.stderr)
keep_off = set(decl_lines[d] for d in keep)
with open(inp, 'rb') as f, open(outp, 'wb') as g:
    off = 0
    for line in f:
        if line.startswith(DECL_KEYS):
            if off in keep_off: g.write(line)
        else:
            g.write(line)
        off += len(line)
