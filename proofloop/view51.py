"""Self-contained explorer of two experiments. No remote calls."""

from pathlib import Path
from fractions import Fraction
import json, sys

ROOT = Path(__file__).parent


def load(path):
    return json.loads(path.read_bytes())


def build(out):
    tables = []
    for folder in ("timing51", "renew51"):
        report = load(ROOT / folder / "results.json")
        for mode in ("native", "mirror"):
            for arm in ("main", "cut", "bare"):
                q = report[mode][arm]
                t = q["counts"]
                tables.append(
                    [
                        q["n"],
                        q["vs"]["v49"],
                        q["vs"]["v50"],
                        *[
                            float(Fraction(q["swap"][k]["expected"]))
                            for k in ("both", "early", "late")
                        ],
                        t["paid"],
                        t["afford"],
                        t["bridge"],
                        t["realized"],
                    ]
                )
    raw = load(ROOT.parent / "horizon10/transit51.json")
    states = raw["walk"]["states"]
    edges = [
        [i for i, v in enumerate(states) if sum(a != b for a, b in zip(s, v)) == 1]
        for s in states
    ]
    assert sum(map(len, edges)) == 1030 and edges[64] == [41]
    out.write_text(
        PAGE.replace(
            "@@@",
            json.dumps([tables, states, edges, raw["pool"]], separators=(",", ":")),
        ),
        encoding="utf8",
    )


PAGE = """<!DOCTYPE html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>选择时机与未来行动 · 51</title>
<style>
*{box-sizing:border-box}body{background:#f3f2eb;color:#172c39;font:15px/1.55 system-ui,"Microsoft YaHei",sans-serif;margin:0}
main{max-width:1000px;padding:22px;margin:auto}h1,h2,h3{margin:0}h1{font-size:clamp(24px,3.2vw,35px);letter-spacing:-1px}h2{font-size:19px}
.tag{color:#116258;font-size:13px;font-weight:bold;letter-spacing:.07em}
section{background:white;border:1px solid #dbded9;border-radius:14px;padding:22px;margin:17px 0}
.flex,.controls,#links,#trail{display:flex;align-items:center;flex-wrap:wrap;gap:7px}.flex{justify-content:space-between}
select,button{cursor:pointer;border:1px solid #cdd7d6;background:white;color:inherit;padding:7px 12px;border-radius:7px;font-size:14px}
button:hover,select:hover{border-color:#087767}button.on{background:#184e50;color:white;border-color:#184e50}
.two{display:grid;grid-template-columns:1fr 1fr;gap:26px;margin-top:15px}.metric{padding:13px 16px;background:#eef5f2;border-radius:10px}
strong{font-size:24px;color:#066555;font-variant-numeric:tabular-nums}small{color:#536771;font-size:13px}
.bar{display:grid;grid-template-columns:110px 1fr 57px;gap:8px;align-items:center;margin:7px 0}
.bar b{text-align:right}.track{height:13px;background:linear-gradient(90deg,#f3f3ef 49.75%,#77868c 49.75% 50.25%,#f3f3ef 50.25%);position:relative}.track i{position:absolute;top:0;bottom:0;border-radius:2px}
p{margin:9px 0}.evidence{border-left:3px solid #bf603d;padding-left:12px}
#links{gap:4px}#links button{padding:4px 9px;font-variant-numeric:tabular-nums}#links .B{border-color:#b9552e;background:#fff1de}
#cells{display:grid;grid-template-columns:repeat(10,1fr);gap:2px;max-width:345px;margin:8px 0}
#cells span{text-align:center;border-radius:3px;background:#edf2f2;font:15px/1.5 monospace}
#cells .edge{background:#cde6df}#cells .change{background:#ffdac2;color:#813e1a;font-weight:600}
.status{font-size:19px;line-height:1.7}#foot{padding:8px 0;border-top:1px solid #e7e8e2}
@media(max-width:740px){.two{grid-template-columns:1fr;gap:15px}main{padding:12px}section{padding:13px}select{padding:6px 7px}}
</style>
<main><div class="flex"><div class="tag">DAS　/　第 51 轮　·　跨领域实验</div><small>15 个领域　·　840 个新目标</small></div>
<h1>什么时候换路，什么时候保留原行动？</h1>
<section>
<div class="flex"><h2>打乱哪一步，成绩会改变？</h2>
<div class="controls"><select aria-label="面板" id="phase"><option>首测</option><option selected>追加</option></select>
<select aria-label="编码" id="mirror"><option>原编码</option><option>镜像</option></select>
<select aria-label="配置" id="arm"><option>完整前端</option><option>撤 v37</option><option>再撤旧路由</option></select></div></div>
<div class="two"><div id="bars"></div><div><div id="receipt" class="metric"></div><p id="loss"></p></div></div>
<small>各条均为对 v49c 的净胜次数。固定同组行动数量，四个目标的两个起点同步排列。打乱首步后，末步仍依据接收方本身的新反馈。负数表示净负。</small>
</section>
<section><div class="flex"><h2>十阶拉丁方　·　同分状态的不同出路</h2><div id="trail"></div></div>
<div class="two"><div><div id="state" class="metric"></div><p class="evidence">点击可达状态，逐张改写方阵。每一步总分保持在 269 及以上，橙色按钮代表能改写 B 的选择。</p><div id="links"></div><p id="tip"></p></div>
<div><div class="flex"><span id="head"></span><div id="squares"></div></div><div id="cells"></div>
<small>绿色是原题边界。橙色是相对上一个查看状态改变的格子。总分达到 300 才满足完全正交。</small></div></div>
</section><div id="foot"><small>收录从指定起点可达的 96 个状态与 515 条无向边。顶部四个状态可直接跳转，底部按钮只允许走一步。</small></div>
</main>
<script>
const [data,states,adj,pool]=@@@, el=x=>document.getElementById(x);
function update(){
 const file=el('phase').selectedIndex;
 const [n,v,q,b,e,l,c,w,p,a]=data[file*6+el('mirror').selectedIndex*3+el('arm').selectedIndex];
 const scores=[v[0]-v[2],b,e,l],scale=Math.max(1,...scores.map(Math.abs));
 el("bars").innerHTML=scores.map((x,i)=>'<div class="bar"><span>'+["实测净胜","打乱整对","只打乱首步","只打乱末步"][i]+'</span><div class="track"><i style="left:'+(50+Math.min(0,x)*50/scale)+'%;width:'+Math.abs(x)*50/scale+'%;background:'+(x<0?'#bd5837':i?'#679e93':'#006658')+'"></i></div><b>'+x+'</b></div>').join("");
 el('receipt').innerHTML='<small>'+n+' 条配对路径　·　对 v50</small><br><strong>'+q[0]+' 胜　'+q[1]+' 平　'+q[2]+' 负</strong>';
 el('loss').textContent='第 53 步有 '+c+' 次落后，末步 '+w+' 次反超 v49c。先落后仍能超过原分支全部候选的 '+p+' 次机会中，兑现 '+a+' 次。';
}
let prev=9,current=41,grid=0;
function show(next,tab){
 if(next!==current){prev=current;current=next}
 grid=tab===undefined?Math.max(0,states[current].findIndex((v,i)=>v!==states[prev][i])):tab;
 const [a,b,c]=states[current].map(k=>pool[k]),score=(x,y)=>new Set([...x].map((z,j)=>z+y[j])).size;
 const vals=[score(a,b),score(a,c),score(b,c)];
 el('state').innerHTML='<small>状态 '+current+'　·　AB / AC / BC</small><br><strong>'+vals.join(' / ')+'</strong>　共 '+vals.reduce((n,j)=>n+j,0)+' 分<br>下一步有 <b>'+adj[current].length+'</b> 种选择';
 el('trail').innerHTML=[0,9,41,64].map(i=>'<button class="'+(i===current?'on':'')+'" onclick="show('+i+')">'+i+'</button>').join(' → ');
 el('links').innerHTML=adj[current].map(i=>{let letter="ABC"[states[i].findIndex((v,j)=>v!==states[current][j])];return '<button class="'+letter+'" onclick="show('+i+')">'+letter+' · '+i+'</button>'}).join("");
 el('tip').textContent=current===41?'状态 9 也有相同三项覆盖，但无法一步改变 B。':current===64?'改动 B 后，唯一的下一步是撤回。':current===9?'试着走到 41。三项覆盖完全不变，行动范围会发生变化。':'';
 el('head').textContent='方阵 '+"ABC"[grid]+'　与状态 '+prev+' 比较';
 el('squares').innerHTML=[0,1,2].map(i=>'<button class="'+(i===grid?'on':'')+'" onclick="show(current,'+i+')">'+"ABC"[i]+'</button>').join(" ");
 el('cells').innerHTML=[...pool[states[current][grid]]].map((x,i)=>'<span class="'+(pool[states[prev][grid]][i]!==x?'change':i<10||i%10===0?'edge':'')+'">'+x+'</span>').join("");
}
for(let k of ['phase','mirror','arm'])el(k).onchange=update;
update();show(current);
</script></html>"""
if __name__ == "__main__":
    build(Path(sys.argv[1]))
