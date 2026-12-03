"""Maximize the number of split centers on the specified bases."""
from doubles import Formula
from singular import FullFormula
from pathlib import Path
import json, argparse


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs',type=Path)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--kind',choices=['open','full'],default='open')
    parser.add_argument('--selected',default='')
    args=parser.parse_args()
    rows=[]
    for center in json.loads(args.inputs.read_text()):
        if args.selected not in center['name']:continue
        f=(Formula(center['points'],'open') if args.kind=='open' else FullFormula(center['points']))
        for card in range(15,0,-1):
            model=f.solve(card)
            if model is not None:
                break
        rows.append(dict(name=center['name'],split_count=sum(t is not None for t in model),model=model))
        print(center['name'],rows[-1]['split_count'],flush=True)
        args.out.write_text(json.dumps(rows,indent=1)+'\n')


if __name__=='__main__':
    main()
