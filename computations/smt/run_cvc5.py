import sys, cvc5
tm = cvc5.TermManager(); s = cvc5.Solver(tm)
s.setOption('produce-models','false'); s.setLogic('LIA'); s.setOption('tlimit','1800000')
# cvc5 python: parse an SMT-LIB file through the InputParser
from cvc5 import InputParser, SymbolManager
sm = SymbolManager(tm); p = InputParser(s, sm); p.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6, sys.argv[1])
res = None
while True:
    cmd = p.nextCommand()
    if cmd.isNull(): break
    out = cmd.invoke(s, sm)
    if out.strip(): print(out.strip())
