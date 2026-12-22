"""Build a local interactive view from paired records. No network or model access."""

from . import review48 as a, retest48 as b
import sys, json
from pathlib import Path


def records():
    data = []
    for trial, s in enumerate((a, b, b, b)):
        table, _ = s.unpack()
        chunk = []
        for (tag, k), rows in table.items():
            batch, design, flip = map(int, k.split("_"))
            for z in rows:
                for h, arm in enumerate(a.ARMS):
                    r = z[arm]
                    info = int(r["reached"])
                    if trial == 0:
                        path = r["id"]["real"]
                        d = r["delta"]
                    elif trial == 1:
                        path = r["chosen"]["active"]
                        d = r["duels"]
                    else:
                        m = ("forceF", "forceL")[trial - 2]
                        path = r["chosen"][m]
                        d = {key: r["pair"][path][x] for key, x in r["chosen"].items()}
                        d.update({k: d[m + k] for k in ("0", "1", "reverse")})
                    chunk.append(
                        [
                            tag,
                            batch,
                            design,
                            flip,
                            h,
                            z["i"],
                            z["j"],
                            path,
                            info,
                            d,
                            r["rel"][4][2],
                        ]
                    )
        data.append(chunk)
    return data


PAGE = """<!doctype html><html lang=zh-CN><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1"><title>预测分叉 · 观测回执</title>
<style>
*{box-sizing:border-box}body{font:15px/1.6 'Microsoft YaHei',sans-serif;color:#1b3041;background:#f3f6f5;margin:0 auto;padding:24px;max-width:1100px}small,footer,.quiet{font-size:13px;color:#536675}header{font-weight:700;color:#186758;letter-spacing:1px}h1{font-size:30px;margin:6px 0}h2{font-size:18px;margin:0}p{margin:5px 0}nav{display:flex;gap:7px;flex-wrap:wrap;margin:15px 0}select,button{font:inherit;color:inherit;padding:7px 9px;background:#fff;border:1px solid #bbcbcd;border-radius:7px;cursor:pointer}#cards{display:grid;grid-template-columns:repeat(5,1fr);gap:10px}
article,section{border-radius:11px;background:white;padding:14px 17px;border:1px solid #dce4e3}strong{display:block;font-size:25px;font-variant-numeric:tabular-nums}
.grid{display:grid;grid-template-columns:1.12fr 1fr;gap:14px;margin:13px 0}.domain{display:grid;grid-template-columns:95px 1fr 68px;align-items:center;gap:4px;font-size:13px;margin:5px 0;cursor:pointer;padding:1px;border-radius:4px}.domain:hover,.on{background:#e6efee}.bar{display:flex;align-items:center;height:15px;background:linear-gradient(90deg,#f1f5f6 49.8%,#859596 49.9%,#859596 50.1%,#f1f5f6 50.2%)}.bar div{display:flex;width:50%;height:9px}.bar div:first-child{justify-content:flex-end}.bar i{background:#bd522d}.bar b{background:#098270}.num{text-align:right;font-variant-numeric:tabular-nums}.good{color:#077563}.bad{color:#b94a20}table{width:100%;border-collapse:collapse;font-size:14px;margin:10px 0}th,td{padding:5px 3px;text-align:right;border-bottom:1px solid #e1e9eb}td:first-child,th:first-child{text-align:left}.cut{padding-top:8px;margin-top:12px;border-top:1px solid #d5e2df}#example{font-size:14px;padding:10px;background:#f1f6f5;border-radius:7px}button{font-size:13px;margin-top:8px}button:disabled{opacity:.5}footer{margin-top:10px}
@media(max-width:750px){body{padding:12px}.grid{grid-template-columns:1fr}#cards{grid-template-columns:repeat(3,1fr)}article{padding:10px}h1{font-size:24px}}
</style>
<header>研究记录　 /　48　 ·　冻结后回放</header>
<h1>提前观察，能选对后两步吗？</h1>
<p id="what"></p>
<nav><select id=trial aria-label="轮次"><option>首测 · 后果预测</option><option>追加 · 自由选择</option><option>追加 · 强制先全读</option><option>追加 · 强制先晚隔离</option></select>
<select id=arm aria-label="工具"><option>完整前端</option><option>撤除 v37</option><option>再撤后端配置</option></select>
<select id=flip aria-label="编码"><option>原编码</option><option>镜像编码</option></select>
<select id=which aria-label="对照"></select>
<select id=scope aria-label="记录"><option>全部轨迹</option><option>仅到达晚分叉</option><option>仅未到达</option></select></nav>
<div id=cards></div>
<div class=grid><section><h2>各领域的直接胜负</h2>
<small>点选领域查看明细，再点一次复原。横条不含平局。</small>
<div id=bars></div><small class=bad>← 负</small><small class=good style="float:right">胜 →</small></section>
<section><h2 id=title></h2><div id=summary></div>
<h2 class=cut>逐条查看有胜负的记录</h2><div id=example></div>
<button id=prev>上一条</button> <button id=next>下一条</button> <button id=back>复原全部</button></section></div>
<footer>每组共享 18 次先验，评分目标各用 54 次。相同目标的两种起点、镜像和撤工具记录相关。每条胜负均来自同题最终损失的直接比较。切换下拉框只重读冻结结果，不会重新训练。</footer>
<script>
const all=DATA;
const el=id=>document.getElementById(id);
const ix=id=>el(id).selectedIndex;
const common={read:'全程全读',previous:'旧乘积规则',late:'固定晚做',both:'双点各买一次',first:'不改晚分叉',start:'只用旧史',fixed:'固定规则档案',joint:'比较获益与损失率'};
const controls={reverse:'翻转反馈',0:'固定未改善',1:'固定改善',active:'自由选择',...common};
const names=[{previous:'旧乘积规则',single:'动态单特征',local:'局部扰动',retry:'重启',...common},{real:'首测主策略',stump:'动态单特征',local:'局部扰动',retry:'重启',blind:'撤掉新反馈',...common},controls,controls];
let domain='',pointer=0;
function fill(){el('which').innerHTML=Object.entries(names[ix('trial')]).map(([k,v])=>'<option value="'+k+'">'+v+'</option>').join('');if(ix('trial')>=2)el('which').value='reverse'}
function render(){
 const phase=ix('trial'),key=el('which').value,scope=ix('scope'),v=r=>r[9][key];
 const base=all[phase].filter(r=>r[3]===ix('flip')&&r[4]===ix('arm')&&(!scope||r[8]===2-scope));
 const rows=base.filter(r=>!domain||domain===r[0]);
 const score=z=>[z.filter(r=>v(r)>0).length,z.filter(r=>v(r)<0).length,z.filter(r=>v(r)===0).length];
 const [w,l,t]=score(rows);
 el('what').textContent=['在第 52 步，预测改走晚分支的后果。原编码和镜像分开计数。','允许先走一步再决定是否转向。系统最终选择的规则不依赖第 53 步结果。','先买全读首点，符合条件且未改善时改买另一点。','先买晚隔离首点，符合条件且未改善时改买另一点。'][phase];
 el('cards').innerHTML=['记录','胜','负','平','到达晚分叉'].map((label,j)=>'<article>'+label+'<strong class="'+['','good','bad','',''][j]+'">'+[rows.length,w,l,t,rows.filter(r=>r[8]).length][j]+'</strong></article>').join('');
 const stats=Array.from(new Set(base.map(r=>r[0]))).map(tag=>[tag,...score(base.filter(r=>r[0]===tag))]);
 const max=Math.max(1,...stats.flatMap(z=>z.slice(1,3)));
 el('bars').innerHTML=stats.map(([tag,a,b])=>'<div class="domain '+(tag===domain?'on':'')+'" role=button tabindex=0 data-tag="'+tag+'"><span>'+tag+'</span><div class=bar><div><i style="width:'+100*b/max+'%"></i></div><div><b style="width:'+100*a/max+'%"></b></div></div><span class=num>'+a+' / '+b+'</span></div>').join('');
 el('bars').querySelectorAll('.domain').forEach(x=>{x.onclick=()=>{domain=x.dataset.tag===domain?'':x.dataset.tag;pointer=0;render()};x.onkeydown=e=>{if(e.key==='Enter')x.click()}});
 el('title').textContent=(domain||'全部领域')+'　对照为'+names[phase][key];
 let html='<table><tr><th>批次或起点</th><th>胜</th><th>负</th><th>平</th><th>净胜</th></tr>';
 [['第一批',1,0],['第二批',1,1],['起点一',2,0],['起点二',2,1]].forEach(([label,j,q])=>{const [a,b,c]=score(rows.filter(r=>r[j]===q));html+='<tr><td>'+label+'</td><td>'+a+'</td><td>'+b+'</td><td>'+c+'</td><td class="'+(a>b?'good':a<b?'bad':'')+'">'+(a-b)+'</td></tr>'});
 el('summary').innerHTML=html+'</table><small>两种切分使用同一组记录，不能累加。</small>';
 const ex=rows.filter(r=>v(r)).sort((a,b)=>v(a)-v(b));
 const r=ex[pointer];
 el('example').innerHTML=r?'<b>'+(pointer+1)+' / '+ex.length+'　'+r[0]+' · 第 '+(r[1]+1)+' 批 · 起点 '+(r[2]+1)+'</b><br>组号 '+r[5]+'，目标 '+r[6]+'　'+['全读','晚隔离','双点','早隔离'][r[7]]+'　'+(r[8]?'晚做'+['负','平','胜'][r[10]+1]:'未到晚分叉')+'<br>相对'+names[phase][key]+' <b class="'+(v(r)>0?'good':'bad')+'">'+(v(r)>0?'胜':'负')+'</b>':'这组设置下没有分出胜负的记录。';
 el('prev').disabled=pointer===0;el('next').disabled=pointer>=ex.length-1;
}
document.querySelectorAll('select').forEach(x=>x.onchange=()=>{pointer=0;domain='';if(x.id==='trial')fill();render()});
el('next').onclick=()=>{pointer++;render()};el('prev').onclick=()=>{pointer--;render()};
el('back').onclick=()=>{domain='';pointer=0;document.querySelectorAll('select').forEach(e=>e.selectedIndex=0);fill();render()};
fill();render();
</script></html>"""

if __name__ == "__main__":
    data = records()
    assert list(map(len, data)) == [4800, 3600, 3600, 3600]
    Path(sys.argv[1]).write_text(
        PAGE.replace("DATA", json.dumps(data, separators=(",", ":"))), encoding="utf8"
    )
