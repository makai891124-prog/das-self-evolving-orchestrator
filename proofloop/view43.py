"""Offline interactive browser of paired terminal scores. Generate to a local file with python -m proofloop.view43 path.html."""

import json, sys
from pathlib import Path
from .review43 import extract

PAGE = """<!doctype html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>行动之后 · v43 分支复盘</title>
<style>
*{box-sizing:border-box}body{background:#f6f5f0;color:#162a32;font:16px/1.55 system-ui,'Microsoft YaHei',sans-serif;margin:0}main{max-width:990px;margin:1.6rem auto;padding:0 18px}h1{font-size:clamp(26px,4vw,39px);letter-spacing:-.04em;margin:.25em 0}
small,.note{color:#526870;font-size:14px}select,button{font:inherit;color:inherit;border:1px solid #a6bab7;border-radius:6px;background:white;padding:.38em .6em;max-width:100%}button{cursor:pointer}button:hover,button:focus{background:#e3ecea}
nav{display:flex;gap:.6em;flex-wrap:wrap;margin:.85em 0;align-items:center}
#detail{background:#fff;padding:1.2em;border:1px solid #c9d2cd;border-radius:12px}
#grid{display:grid;grid-template-columns:1.25fr repeat(4,1fr);align-items:stretch;gap:.45em;margin:1em 0}
#grid b{display:flex;align-items:center;justify-content:center;text-align:center;font-size:14px}#grid button{min-height:72px;font-weight:700;font-size:19px;position:relative}
#grid button span{display:block;font-size:12px;font-weight:500}
.up{background:#d2eee6;color:#075642}.down{background:#f5ddd4;color:#883922}
.old{border:2px dashed #4b5364}.pick{box-shadow:inset 0 0 0 3px #134db3}
#result{font-size:19px;font-weight:650}#case{font-size:14px;color:#32546c}#inspect{padding:.8em;background:#eef1f4;border-radius:6px} #pool{flex:1;min-width:165px}
@media(max-width:590px){main{padding:0 9px}#detail{padding:.6em}#grid{gap:4px}#grid button{padding:3px}#grid b{font-size:12px}#grid button span{font-size:11px}}
</style>
<main><small>研究记录　/　V43　·　10 个领域　·　4,096 条配对记录</small>
<h1>多留一条路，最后走对了吗？</h1>
<div>每一行先选一种中段行动，再看四种末段行动各自会怎样。点选格子查看反事实结果。</div>
<nav><select aria-label="案例类型" id="type"><option>选项增加却输掉</option><option>四种末段均严格改善</option><option>路径增多但有效选项未增</option><option>旧策略与新路由打平</option><option>全部记录</option></select><select aria-label="编码" id="mode"><option>原编码</option><option>反转编码</option></select><select aria-label="上游" id="arm"><option>保留 v37</option><option>换回 v31</option></select></nav>
<nav><button id="back">上一条</button><select id="pool" aria-label="记录"></select><button id="next">下一条</button><small id="total"></small></nav>
<section id="detail"><div id="case"></div><div id="result"></div><div id="grid"></div>
<div id="inspect"></div>
<p class="note">蓝框是实际方案，虚线框是原方案。格中数字是该方案逐一对战同一条记录中 16 种方案的胜次减负次，不可跨题比较。绿色胜过原方案，橙色落后。★ 表示通过续行检查。带替换表示曾在重复提议时补采样。</p>
</section>
<p class="note">续行检查要求在末段中途不落后于原轨迹、末段改善其起点且最终严格战胜原方案。有效终点按最优坐标去重。各设计、编码与前缀共享目标。每题只部署一条轨迹，其余分支在决策冻结后独立重放。</p></main>
<script>
const rows=DATA43;
const $=id=>document.getElementById(id), name43=['排序','稳定','锁定','预测'],domains={bbob:'连续优化',bits:'位串',digits:'手写数字',cuts:'图割',iris:'覆盖',independent:'独立集',matching:'匹配',regression:'回归',medoids:'选址',classifier:'分类'};
let pool=[];
function choose(){
 const t=$('type').selectedIndex;
 pool=rows.filter(r=>r.m===$('mode').selectedIndex&&r.a===$('arm').selectedIndex&&[r.inc>0&&r.win<0,r.v.every(x=>x>0),r.more>0&&r.inc<=0,r.win===0,true][t]);
 $('pool').replaceChildren(...pool.map((r,i)=>new Option(r.label,i)));
 $('total').textContent=pool.length+' 条';
 $('back').disabled=$('next').disabled=pool.length<2;
 $('detail').hidden=!pool.length;
 if(pool.length)draw();
}
function draw(){
 const r=pool[$('pool').selectedIndex], q=r.q*5, k=r.k, i=Math.floor(k/4);
 $('case').textContent=r.label+'　·　'+(r.g?'接受提案':'沿用旧决定')+'　·　末段起于第 '+(r.at+1)+' 次求值';
 $('result').textContent='有效终点 '+r.opt[r.q]+' → '+r.opt[i]+' 个，最终'+['输','平','赢'][r.win+1];
 const g=$('grid');g.replaceChildren();
 function lab(s){const b=document.createElement('b');b.textContent=s;g.append(b)}
 lab('中段 ↓ 末段 →');name43.forEach(lab);
 function inspect(j){const m=Math.floor(j/4), e=j%4;
 $('inspect').textContent=name43[m]+' → '+name43[e]+'。该中段有 '+r.opt[m]+' 个有效终点。固定末段为“'+name43[e]+'”，和原中段相比，结果'+['更差','相同','更好'][1+r.c[j]]+'。'+(r.u[j]?'通过续行检查。':'未通过续行检查。')+(r.f[j]?'使用了 '+r.f[j]+' 次补采样。':'')}
 r.s.forEach((v,j)=>{if(j%4===0)lab(name43[j/4]+' · '+r.opt[j/4]+' 个');
 const b=document.createElement('button');b.className=(v>r.s[q]?'up':v<r.s[q]?'down':'')+(j===k?' pick':'')+(j===q?' old':'');
 b.textContent=(v>0?'+':'')+v+(r.u[j]?' ★':'');
 const l=document.createElement('span');l.textContent=[j===q?'原':'',j===k?'实':'',r.f[j]?'替换':''].filter(Boolean).join(' · ');b.append(l);
 b.onclick=()=>inspect(j);g.append(b)});inspect(k);
}
for(const id of ['mode','type','arm'])$(id).onchange=choose;
$('pool').onchange=draw;
function step(i){if(pool.length){$('pool').selectedIndex=($('pool').selectedIndex+i+pool.length)%pool.length;draw()}}
$('back').onclick=()=>step(-1);$('next').onclick=()=>step(1);
for(const r of rows)r.label=domains[r.t]+'　批'+r.b+' / 设计'+r.o+' / 组'+r.i+' / 题'+r.j;
choose()
</script></html>"""


def generate():
    _, data = extract()
    rows = []
    for (t, key), group in data.items():
        b, o, m = map(int, key.split("_"))
        for x in group:
            for a, label in enumerate(("main", "bare")):
                r = x[label]
                c = r["counts"]
                q = r["q"]
                k = r["plan"]
                v = c[k // 4]
                rows.append(
                    dict(
                        t=t,
                        b=b,
                        o=o,
                        m=m,
                        i=x["i"],
                        j=x["j"],
                        a=a,
                        q=q,
                        k=k,
                        g=r["enabled"],
                        at=r["pivot"],
                        inc=v["options"] - c[q]["options"],
                        more=v["paths"] - c[q]["paths"],
                        win=r["delta"]["old"],
                        v=v["versus"],
                        s=r["score"],
                        opt=[z["options"] for z in c],
                        f=r["fallback"],
                        c=[w for z in c for w in z["versus"]],
                        u=[w for z in c for w in z["viable"]],
                    )
                )
    assert len(rows) == 4096
    return PAGE.replace("DATA43", json.dumps(rows, separators=(",", ":")))


if __name__ == "__main__":
    Path(sys.argv[1]).write_text(generate(), encoding="utf8")
