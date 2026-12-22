"""Offline workbench for v43 losses. All cells come from measured trajectories."""

from .review44 import ROOT, load
from pathlib import Path
import sys, json

PAGE = """<!doctype html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>第 49 步 · 撤销实验</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f2f4f3;color:#133238;font:16px/1.6 system-ui,'Microsoft YaHei',sans-serif}
main{max-width:970px;margin:auto;padding:28px 18px}h1{font-size:clamp(24px,4vw,36px);letter-spacing:-.04em;margin:.2em 0}h2{font-size:19px;margin:0 0 .45em}
section{border-radius:12px;background:white;border:1px solid #d0dad8;padding:18px;margin:14px 0}small,.note{color:#506972;font-size:14px}
button,select{font:inherit;cursor:pointer;border-radius:7px;border:1px solid #a9bdbd;padding:6px 12px;background:white;color:inherit}button:hover,button:focus{border-color:#144c8a;background:#eaf4ff}
nav{display:flex;flex-wrap:wrap;gap:.6em;margin-top:14px;align-items:center}select{flex:1;min-width:50%;max-width:100%}
#timeline,#outcome,#trials{display:grid;gap:.48em;margin:14px 0;grid-template-columns:repeat(auto-fit,minmax(59px,1fr))}
#outcome{grid-template-columns:repeat(4,1fr)}
.tile,#trials button{text-align:center;min-height:68px;padding:8px;border-radius:7px;background:#eef2f3}
.tile b,#trials strong{display:block;font-size:19px}
#trials .hidden{background:#fff1cd;border:1px dashed #a07425}#trials .hidden strong{text-decoration:line-through}
.tile.up{background:#d6f1e5;color:#105d45}.tile.down{background:#f8e3dd;color:#8c3721}.pivot{outline:3px solid #164771;outline-offset:1px}
#caption{font-weight:650;margin:12px 0}#info{margin-top:8px}
@media(max-width:520px){section{padding:11px}#timeline{grid-template-columns:repeat(5,1fr)}#trials{grid-template-columns:repeat(5,1fr);gap:4px}#trials button,.tile{font-size:14px;padding:5px}}
</style>
<main><small>V44　/　历史失败复盘　·　23 条记录　·　2,752 个实际分支</small>
<h1>第 49 步，选择还剩多少？</h1>
固定已付费历史，改变后续生成器可以看到的试探。以下胜负均与同题的 v42 后续控制器比较。
<nav><button id="prev">上一条</button><select id="row" aria-label="选择旧失败"></select><button id="next">下一条</button></nav>
<section><h2>如果等到另一个时刻才承诺</h2>
<div id="timeline"></div><div class="note">数字是已经花掉的查询次数。每格取从那一刻起锁定一个法则的四种结果中最好的一种，蓝框表示本实验固定的第 49 次。</div></section>
<section><h2>让某次试探退出工作记忆</h2>
点选下方的试探来隐藏或恢复它。负数代表比中点最优值更好，大小为名次差。无论如何选择，剩余查询始终只有五次。
<div id="trials"></div>
<nav><button id="restore">全部保留</button><button id="clear">全部隐藏</button><button id="best">查看最少隐藏的最优解</button><select aria-label="选择自动发现的程序" id="prog"><option>手动组合</option><option>程序一 · 稳定</option><option>程序二 · 预测</option><option>程序三 · 稳定</option><option>程序四 · 稳定</option></select></nav>
<div id="caption"></div><div id="outcome"></div><div id="info" class="note"></div></section>
<div class="note">这些分支已实际重放。恢复是切换到另一条历史实验记录，真实求解不会退还查询次数。程序从这组旧记录归纳，不能用这里的最佳结果代替盲测成绩。</div></main>
<script>
const data=PAYLOAD, $=id=>document.getElementById(id),find=i=>data[i], names=['排序','稳定','锁定','预测'],score=v=>['输','平','赢'][v+1];
let r,m;
function tile(id,label,v,p=false){const t=document.createElement('div');t.className='tile '+(v>0?'up':v<0?'down':'')+(p?' pivot':'');t.textContent=label;const b=document.createElement('b');b.textContent=score(v);t.append(b);$(id).append(t)}
function setMask(a,idx=0){m=[...a];$('prog').selectedIndex=idx;
 $('trials').replaceChildren();m.forEach((k,i)=>{const b=document.createElement('button');b.className=k?'':'hidden';b.textContent='第'+(r.n+i+1)+'次';const d=document.createElement('strong');d.textContent=r.trial[i];b.append(d,k?'保留':'已隐藏');b.onclick=()=>{m[i]=1-m[i];setMask(m)};$('trials').append(b)});
 let z=r.raw.find(t=>t.keep.join('')===m.join(''));$('outcome').replaceChildren();
 z.grid.forEach(([v,f],i)=>tile('outcome',names[i]+(f?' *':''),v,idx&&r.offers[idx-1][1]===i));
 $('caption').textContent='已隐藏 '+m.filter(x=>!x).length+' 次试探，当前最好的末段结果为'+score(Math.max(...z.grid.map(a=>a[0])))+'。';
 $('info').textContent='星号表示使用过补采样。'+(idx?'蓝框标出该程序选择的末段法则。':'')+'这条旧案最多能'+score(r.limit)+'。'}
function show(){r=find($('row').selectedIndex);$('timeline').replaceChildren();r.time.forEach(([t,y])=>tile('timeline',t,y,t===49));setMask(r.raw[0].keep)}
data.forEach((x,i)=>$('row').add(new Option((i+1)+' / 23　'+x.key.join(' · ')+'　最高可'+score(x.limit),i)));
$('row').onchange=show;
function shift(d){$('row').selectedIndex=($('row').selectedIndex+d+data.length)%data.length;show()}
$('prev').onclick=()=>shift(-1);$('next').onclick=()=>shift(1);$('best').onclick=()=>setMask(r.raw.find(z=>z.grid.some(q=>q[0]===r.limit)).keep);$('clear').onclick=()=>setMask(m.map(()=>0));$('restore').onclick=()=>setMask(m.map(()=>1));
$('prog').onchange=()=>{let i=$('prog').selectedIndex;setMask(i?r.offers[i-1][0]:r.raw[0].keep,i)};
show()
</script></html>"""


def generate():
    data = load(ROOT / "escape44.json")["data"]
    totals = load(ROOT / "expiry44.json")["losses"]
    programs = load(ROOT / "reopen44/programs.json")["programs"]
    from .reopen44.discover import project

    for i, r in enumerate(data):
        r["limit"] = max(v for z in r["raw"] for v, f in z["grid"])
        r["time"] = [
            [x["c"], x["one"]]
            for u in totals
            if u["key"] == r["key"]
            for x in u["records"]
        ]
        r["offers"] = []
        for p in programs:
            m = list(project(r["trial"], p["prog"]))
            assert (
                next(x["grid"][p["law"]][0] for x in r["raw"] if x["keep"] == m)
                == p["results"][i]
            )
            r["offers"].append([m, p["law"]])
    data.sort(
        key=lambda r: (r["limit"], sum(z >= 0 for t, z in r["time"])), reverse=True
    )
    return PAGE.replace("PAYLOAD", json.dumps(data, separators=(",", ":")))


if __name__ == "__main__":
    Path(sys.argv[1]).write_text(generate(), encoding="utf8")
