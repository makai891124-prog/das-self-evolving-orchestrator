"""Local paired explorer. No network dependencies, no policy selection or persistence."""

from . import review46 as a, retest46 as b
from pathlib import Path
import json, sys


def records():
    data = []
    for k, study in enumerate([a, b]):
        d = study.load(study.ROOT / ("review46.json" if k == 0 else "retest46.json"))
        table, _ = study.unpack()
        for mode, m in enumerate(("native", "mirror")):
            for arm in study.ARMS:
                obj = d[m][arm]
                rows = []
                for (t, key), group in table.items():
                    if int(key[-1]) != mode:
                        continue
                    for z in group:
                        r = z[arm]
                        w, l = (int(r[s], 16) for s in ("win", "loss"))
                        selected = r["codes"][("shared", "policy_net")[k]]
                        seq = [a.bound(w, l, selected, i) for i in range(6)]
                        first = [a.bound(w, l, 256 * j, 1) for j in range(4)]
                        short = [t, int(key[0]), seq, first]
                        if k:
                            short += [
                                r["root"][39] if r["root"] else -1,
                                r["relative"][b.EARLY],
                                r["relative"][b.LATE],
                                r["root"][16] if r["root"] else -1,
                            ]
                        rows.append(short)
                assert len(rows) == obj["total"]["n"]
                data.append(rows)
    return data


PAGE = """<!doctype html><html lang="zh-CN"><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">
<title>记忆与选择 · 两次前瞻实验</title>
<style>
*{box-sizing:border-box}body{margin:0 auto;padding:28px 26px 20px;max-width:1060px;font:15px/1.6 "Microsoft YaHei",system-ui,sans-serif;color:#173445;background:#f4f6f4}
header{display:flex;justify-content:space-between;align-items:center;font-size:13px;letter-spacing:1px;color:#166654;font-weight:bold}
h1{font-size:31px;margin:9px 0}h2{font-size:19px;margin:0 0 6px}p{margin:5px 0 12px}small,footer{font-size:13px;color:#496172}
nav{display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin:16px 0}select,button{padding:6px 10px;background:white;border:1px solid #adbfbe;border-radius:7px;color:inherit;font:inherit;cursor:pointer}select:focus,button:focus{outline:2px solid #0c9189}
#cards{display:grid;grid-template-columns:repeat(4,1fr);gap:10px}
article,section{padding:17px 19px;border:1px solid #d9e1df;border-radius:12px;background:#fff}
article strong{display:block;font-size:27px;font-variant-numeric:tabular-nums}#cards article:nth-child(2){color:#146959}#cards article:nth-child(3){color:#a64b26}
.grid{display:grid;grid-template-columns:1.25fr 1fr;gap:12px;margin:12px 0}
.row{display:grid;grid-template-columns:58px 1fr 45px 43px;gap:4px;align-items:center;min-height:34px;font-variant-numeric:tabular-nums}
.row i{display:block;height:11px;border-radius:2px}.row b,.row em{text-align:right;font-style:normal}.row b{color:#116753}.row em{color:#b54a21}
.bar{display:flex;align-items:center;gap:1px}.row:first-child{font-size:13px}.row span:first-child{font-size:13px}
table{width:100%;border-collapse:collapse;margin:10px 0}th,td{font-weight:normal;text-align:right;padding:5px 0;border-bottom:1px solid #e6edeb;font-variant-numeric:tabular-nums}th{color:#496172;font-size:13px}td:first-child,th:first-child{text-align:left}tr:last-child td{font-weight:bold;color:#116753}
#info{background:#edf4f3;border:0;padding:14px 18px;margin-bottom:10px}#sld{display:flex;gap:10px;align-items:center}input{flex:1;accent-color:#126a59}footer{padding:5px 0}
@media(max-width:810px){.grid{grid-template-columns:1fr}#cards{grid-template-columns:1fr 1fr}body{padding:15px}h1{font-size:24px}}
</style>
<header><span>DAS　/　V46　·　反事实回放</span><span>11 个领域　·　4 批</span></header>
<h1>多保住一条胜路，会多付出什么？</h1>
<p>每题最后五步有 1,024 种操作时序。锁定已经做出的选择，枚举剩余时序，检查还有没有胜路，或是否已注定落败。</p>
<nav>
<select id=trial aria-label=实验><option>首轮 · 共享规则</option><option>追加 · 二类决策</option></select>
<select id=arm aria-label=前端><option>完整前端</option><option>只撤前端模型</option><option>再切换旧路由</option></select>
<select id=flip aria-label=编码><option>原编码</option><option>镜像编码</option></select>
<select id=batch aria-label=批次><option>两批合计</option><option>第一批</option><option>第二批</option></select>
<select id=domain aria-label=领域></select>
</nav>
<div id=cards></div>
<div class=grid><section><h2>胜路如何消失</h2><small>每行使用同一批记录，右侧显示可赢数和必败数。</small><div id=bars></div></section>
<section><h2>第一步值得改吗？</h2><small>只锁定第一步，后续逐题取最有利选择。</small><div id=table></div></section></div>
<section id=info></section>
<footer>基准为 v43 全可见路径。胜负是同题直接比较。其余轨迹最多追平。起点、镜像和同一数据集的子题相关，不能把记录数当作独立样本数。所有滑动试验仅用于事后反证。</footer>
<script>
const all=PAYLOAD, el=s=>document.getElementById(s), idx=s=>el(s).selectedIndex;
const pair=(rows,f)=>[rows.filter(x=>f(x)>0).length,rows.filter(x=>f(x)<0).length];
let limit=16;
function fill(){let sel=el('domain'),last=sel.value;sel.innerHTML='';sel.add(new Option('全部领域','*'));[...new Set(all[3*idx('flip')].map(x=>x[0]))].sort().forEach(t=>sel.add(new Option(t,t)));if([...sel.options].some(o=>o.value===last))sel.value=last}
function render(){
let t=idx('trial'),d=el('domain').value,b=idx('batch'),rows=all[6*t+3*idx('flip')+idx('arm')].filter(x=>(!b||x[1]===b-1)&&(d==='*'||x[0]===d)),n=rows.length;
const steps=Array.from({length:6},(_,i)=>pair(rows,r=>r[2][i])),[w,l]=steps[5],mx=Math.max(1,...steps.map(x=>x[0]+x[1]));
el('cards').innerHTML=['轨迹总数','终局胜','终局负','终局净胜'].map((name,i)=>'<article>'+name+'<strong>'+[n,w,l,w-l][i]+'</strong></article>').join('');
el('bars').innerHTML='<div class=row><span>锁定</span><span></span><b>可赢</b><em>必败</em></div>'+steps.map(([w,l],i)=>'<div class=row><span>'+i+' 步</span><div class=bar><i style="background:#238977;width:'+w*99/mx+'%"></i><i style="background:#db7848;width:'+l*99/mx+'%"></i></div><b>'+w+'</b><em>'+l+'</em></div>').join('');
let first=Array.from({length:4},(_,i)=>pair(rows,x=>x[3][i]));first.push(steps[1]);
el('table').innerHTML='<table><tr><th>首步</th><th>可赢</th><th>必败</th><th>差额</th></tr>'+first.map(([w,l],i)=>'<tr><td>'+['全部可见','隔离排序','隔离生成','双隔离','实际路由'][i]+'</td><td>'+w+'</td><td>'+l+'</td><td>'+(w-l)+'</td></tr>').join('')+'</table>';
if(!t){let opened=rows.filter(x=>x[3][0]<1&&x[2][1]>0);el('info').innerHTML='<h2>对照全读首步</h2>路由打开 '+opened.length+' 条原本第一步后无法获胜的路径，最后兑现 '+opened.filter(x=>x[2][5]>0).length+' 条。另有 '+steps[1][1]+' 条在第一步后必败。'}
else{
 el('info').innerHTML='<h2>改动二分阈值会怎样？</h2><div id=sld><label for=range>五近邻名次和大于 <b id=number></b> 则提前</label><input id=range type=range min=-1 max=245 value="'+limit+'"><button id=back>恢复冻结值 16</button></div><div id=what></div>';
 function recalc(){limit=Number(el('range').value);el('number').textContent=limit;let [w,l]=pair(rows,x=>x[4]>limit?x[5]:x[6]);el('what').textContent='第 50 次或第 53 次隔离排序。当前模拟为 '+w+' 胜、'+l+' 负，净胜 '+(w-l)+'。上方保留冻结成绩。四个候选都相同时，几何项统一置零。'}
 el('range').oninput=recalc;el('back').onclick=()=>{el('range').value=16;recalc()};recalc()}}
document.querySelectorAll('select').forEach(s=>s.onchange=()=>{if(s.id==='flip')fill();render()});fill();render()
</script></html>"""
if __name__ == "__main__":
    Path(sys.argv[1]).write_text(
        PAGE.replace("PAYLOAD", json.dumps(records(), separators=(",", ":"))),
        encoding="utf8",
    )
