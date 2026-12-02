"""Negative control: the independent verifier must reject a too-small half size (R=100, s=46)."""
import runpy, dataclasses
mod = runpy.run_path(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'verify_independent.py'), run_name='lib')
T = mod['TESTS']
for t, s in [(T[0], 46), (T[0], 47), (T[2], 47), (T[-1], 2300)]:
    t2 = dataclasses.replace(t, half_size=s)
    print(t.inverse_deficit, s, mod['check_row'](mod['Row'](t2))[:90], flush=True)
