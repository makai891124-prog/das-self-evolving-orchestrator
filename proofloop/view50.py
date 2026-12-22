"""Render an offline comparison with the finite Latin-square witnesses."""

from pathlib import Path
import json, sys

ROOT = Path(__file__).parent


def make(path):
    raw = json.loads((ROOT / "credit50.json").read_bytes())["option50"]
    latin = json.loads((ROOT.parent / "horizon10/advance50.json").read_bytes())
    data = {
        k: {a: [q["n"], q["vs"], q["counts"], q["shuffle"]] for a, q in section.items()}
        for k, section in raw.items()
    }
    doc = PAGE.replace(
        "@@DATA@@",
        json.dumps([data, latin["start"], latin["end"]], separators=(",", ":")),
    )
    path.write_text(doc, encoding="utf8")


PAGE = """<!DOCTYPE html><html lang="zh-CN"><meta charset="utf-8"><title>什么时候值得重构 · 第五十轮</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
*{box-sizing:border-box}body{margin:0;background:#f4f4ef;color:#172b38;font:15px/1.6 system-ui,"Microsoft YaHei",sans-serif}
main{width:min(980px,94vw);margin:32px auto}header,.line,.tabs{display:flex;align-items:center;justify-content:space-between;gap:10px;flex-wrap:wrap}
small,.tag{color:#4c646b;font-size:13px}.tag{font-weight:700;letter-spacing:.11em;color:#126357}
h1{letter-spacing:-.04em;font-size:clamp(24px,4vw,38px);margin:3px 0 17px}h2{font-size:19px;margin:0}
section{padding:21px 25px;border:1px solid #d9e0de;background:white;margin:15px 0;border-radius:14px}
select,button{border:1px solid #cdd7d5;padding:8px 13px;background:#fff;border-radius:8px;color:#203942;font:inherit;cursor:pointer}
button.on{background:#174955;color:white;border-color:#174955}
.cards{display:grid;grid-template-columns:repeat(3,1fr);gap:12px;margin:20px 0}.cards div{background:#f1f6f4;padding:13px 17px;border-radius:10px}
b{font-weight:650;font-variant-numeric:tabular-nums}strong{display:block;font-size:29px;line-height:1.4;color:#126357}
.bar{display:flex;height:13px;border-radius:5px;overflow:hidden;gap:1px}.bar i:nth-child(1){background:#187966}.bar i:nth-child(2){background:#e6ebe9}.bar i:nth-child(3){background:#c15837}
.row{display:grid;grid-template-columns:175px 1fr 162px;gap:15px;align-items:center;margin:11px 0}
.row b{font-size:14px;text-align:right}p{margin:13px 0 0}.note{border-left:3px solid #c16a47;padding-left:12px}
#grids{display:grid;gap:24px;grid-template-columns:repeat(3,1fr);margin-top:12px}
.grid{display:grid;grid-template-columns:repeat(10,1fr);gap:2px}
.grid i{font:normal 14px/1.45 ui-monospace,monospace;text-align:center;background:#f2f5f4;border-radius:2px}
.grid .diff{background:#ffd7b8;color:#84351f;font-weight:bold}.grid .edge{background:#d7ebe5;color:#0b5b50}
#latin{font-size:18px;letter-spacing:.03em}#actions{display:flex;gap:5px;flex-wrap:wrap}
@media(max-width:680px){main{margin:15px auto}section{padding:15px}.cards{gap:5px}.cards div{padding:7px}strong{font-size:21px}.row{grid-template-columns:1fr 1fr;gap:3px}.bar{grid-row:2;grid-column:1/3}#grids{grid-template-columns:1fr}.grid i{font-size:15px}}
</style><main>
<header><div class="tag">DAS　/　实验 50　 ·　追加盲测</div><small>15 个领域　·　360 个目标　·　每条路径 54 次查询</small></header>
<h1>更新出发点，还是沿用旧行动？</h1>
<section><div class="line"><h2>保持每组改选次数，打乱时机</h2>
<div><select id="mode" aria-label="编码"><option value="native">原编码</option><option value="mirror">镜像编码</option></select>
<select id="arm" aria-label="工具配置"><option value="main">完整前端</option><option value="cut">撤 v37</option><option value="bare">再撤旧路由</option></select></div></div>
<div id="cards" class="cards"></div>
<div class="line"><small>对照项</small><small>🟢 胜　浅灰 平　🟠 负</small></div>
<div id="rows"></div><p class="note" id="note"></p>
<p><small>同一先验组的四个目标共享一次排列，两起点同步置换。机会要求只换中心能胜过全部八个旧候选及预构造。每个起点单计，镜像不含连续函数。置换只检验同组内的选时。</small></p></section>
<section><div class="line"><h2>十阶拉丁方的联合行动</h2><div id="actions"></div></div>
<p id="latin"></p><div id="grids"></div>
<p><small>绿色为指定边界，橙色为相对起点改变的格子。B 全程保留。切换按钮可逐格核对。三对都达到 100 才满足原题。</small></p></section>
</main><script>
const [d,start,end]=@@DATA@@, el=id=>document.getElementById(id);
function draw(){
 const [n,v,c,s]=d[el("mode").value][el("arm").value],p=s.mean.split('/').map(Number),mu=p[0]/(p[1]||1);
 el("cards").innerHTML=[["实际净胜",s.score],["组内打乱均值",mu],["兑现新增机会",c.captured+" / "+c.possible]].map(([k,t])=>"<div><small>"+k+"</small><strong>"+t+"</strong></div>").join("");
 el("rows").innerHTML=[["对 v49c","routing"],["对每次都换中心","conditional"],["触发后对提前构造","paid"]].map(([k,y])=>'<div class="row"><span>'+k+'</span><div class="bar">'+v[y].map(t=>'<i style="flex:'+t+'"></i>').join("")+'</div><b>'+v[y].join("　")+'</b></div>').join("");
 el("note").textContent=n+" 条路径中有 "+c.direct+" 次选择更新中心。打乱时机后，有 "+(s.tail_ppm/10000).toFixed(2)+"% 的排列能达到或超过实测净胜。";
}
function latin(k){
 let a=start.map((z,i)=>((i===0&&(k&1))||(i===2&&(k&2)))?end[i]:z);
 const score=(i,j)=>new Set([...a[i]].map((x,t)=>x+a[j][t])).size,q=[score(0,1),score(0,2),score(1,2)];
 el("actions").innerHTML=["起点","只改 A","只改 C","同时改"].map((x,i)=>'<button class="'+(k===i?'on':'')+'" onclick="latin('+i+')">'+x+'</button>').join("");
 el("latin").innerHTML="AB、AC、BC 覆盖　<b>"+q.join(" / ")+"</b>　　最弱一对　<b>"+Math.min(...q)+"</b>";
 el("grids").innerHTML=a.map((s,j)=>'<div><b>'+"ABC"[j]+'</b><div class="grid">'+[...s].map((t,i)=>'<i class="'+(t!==start[j][i]?'diff':i<10||i%10===0?'edge':'')+'">'+t+'</i>').join("")+'</div></div>').join("");
}
el("mode").onchange=el("arm").onchange=draw;draw();latin(3);
</script></html>"""
if __name__ == "__main__":
    make(Path(sys.argv[1]))
