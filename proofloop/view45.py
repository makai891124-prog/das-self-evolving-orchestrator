"""Build a local, network-free explorer from paired receipts."""

from . import review45 as a, retest45 as b
from pathlib import Path
import sys, json


def bundle():
    data = []
    for study, name, head in [(a, "主测", "full"), (b, "追加", "joint")]:
        for (t, key), rows in study.unpack()[0].items():
            if key[-1] != "0":
                continue
            for row in rows:
                x = row["main"]
                w = int(x["win"], 16)
                s = x["codes"][head]
                label = f"{name} · {t} · {key} · {row['i']}/{row['j']}"
                data.append(
                    [
                        label,
                        x["win"],
                        x["loss"],
                        s,
                        x["r"],
                        int(bool(w and not w & a.MONO)),
                        x["codes"].get("rare"),
                    ]
                )
    return data


HTML = """<!doctype html><html lang=zh><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">
<title>记忆与行动 · v45</title>
<style>
*{box-sizing:border-box}body{margin:0 auto;max-width:1020px;padding:32px 32px 24px;background:#f7f6f1;color:#152f3a;font:16px/1.6 "Microsoft YaHei",system-ui,sans-serif}
header{font-size:13px;letter-spacing:2px;color:#38665f;font-weight:bold}h1{margin:6px 0;font-size:30px}p{margin:6px 0 14px}small,footer{color:#526571;font-size:13px}
section{padding:20px;margin-top:14px;border:1px solid #d7dfdb;border-radius:13px;background:#fff}
button,select{font:inherit;background:white;color:inherit;border:1px solid #acc2c3;border-radius:6px;padding:6px 11px;cursor:pointer;max-width:100%}
button:hover{border-color:#225366}button:focus-visible{outline:3px solid #eb9358}#pick{min-width:40%}
.flex{display:flex;align-items:center;gap:8px;flex-wrap:wrap}#facts{margin:10px 0 0}.badge{font-weight:bold;color:#116a5a}#board{display:grid;grid-template-columns:1.6fr repeat(5,1fr);gap:5px;align-items:stretch;font-size:15px}
#board>*{align-content:center;text-align:center}#board .left{text-align:left;font-size:14px}#board button{display:flex;flex-direction:column;justify-content:center;align-items:center;border:2px solid transparent;font-weight:bold;padding:6px 0;min-height:52px}
#board .sel{border-color:#143243;box-shadow:inset 0 0 0 2px #fff}#board span{font-size:11px;font-weight:400}
h2{font-size:20px;margin:0 0 5px}#result{margin:13px 0 0;padding:12px;background:#f2f6fa;border-radius:7px}footer{margin-top:13px}#controls{margin-top:12px}
@media(max-width:650px){body{padding:10px}section{padding:12px}h1{font-size:24px}#board .left{font-size:11px}#board span{font-size:9px}#board{gap:2px}}
</style>
<header>DAS &nbsp; / &nbsp; V45 &nbsp; · &nbsp; 反事实回放</header>
<h1>成功经验，在哪一步挡住了胜路？</h1>
<p>保留全部成绩，改变最后五次查询时的记忆读取权限。每条记录都能查看 1,024 种时序。</p>
<section>
<div class=flex><select id=filter aria-label="选择样本范围"><option value="hard">必须恢复才可能胜</option><option value="hit">专项模型命中必要恢复</option><option value="any">存在获胜时序</option><option value="all">全部主臂</option></select><select id=pick aria-label="选择轨迹"></select><button id=next>下一条</button></div>
<div id=facts></div>
</section>
<section>
<h2>每次选择后，还剩多少条胜路？</h2>
<p><small>点击任一格更换操作。数字为固定此前所选前缀和该格后，胜过全可见策略的时序数。深框为当前路径。</small></p>
<div id=board></div>
<div id=result aria-live=polite></div>
<div class=flex id=controls><button id=actual>主模型</button><button id=rare>专项模型</button><button id=first>显示一条胜路</button><button id=hold>禁止重新启用</button><button id=reset>全部可见</button></div>
</section>
<footer>仅展示原编码、完整前端。胜路条数包含可能导向同一查询的不同操作，不能解释为概率。全部反事实仅供事后分析。<br>两轮开发集不同，结果分开统计。末五步的行动法则固定为 v43，0 表示全读，1 隔离排序，2 隔离生成，3 同时隔离。</footer>
<script>
const data=DATA, el=s=>document.getElementById(s), items=el('pick'), grid=el('board');
let sample,seq,win,lose,ws;
function bit(s,k){return Number((s>>BigInt(k))&1n)}
function load(i){sample=data[i];win=BigInt('0x'+sample[1]);lose=BigInt('0x'+sample[2]);ws=Array.from({length:1024},(_,k)=>k).filter(k=>bit(win,k));el('rare').hidden=sample[6]===null;path(el('filter').value==='hit'?sample[6]:sample[3]);}
function path(s){seq=[...s.toString(4).padStart(5,'0')].map(Number);paint()}
function paint(){
 const c=parseInt(seq.join(''),4), label=bit(win,c)?'胜':bit(lose,c)?'负':'平';
 el('facts').innerHTML='<b>检查点后名次差</b>　'+sample[4].join('，')+'　<small>负数代表改善</small><br><b>胜路总数</b>　'+ws.length+' / 1,024　<span class=badge>'+(sample[5]?'全部单调隔离时序均无法胜出':'')+'</span>';
 grid.innerHTML='<div></div>'+[50,51,52,53,54].map(n=>'<b>第 '+n+' 次</b>').join('');
 let stop=0;
 ['0　全部可见','1　隔离排序','2　隔离生成','3　同时隔离'].forEach((name,m)=>{
 let z=document.createElement('div');z.className='left';z.textContent=name;grid.append(z);
 seq.forEach((x,t)=>{const size=4**(4-t),a=Math.floor(c/(4*size))*4*size+size*m;
 const n=ws.filter(k=>a<=k&&k<a+size).length,b=document.createElement('button');
 if(!n&&m===x&&(!stop||t+50<stop))stop=t+50;
 b.className=m===x?'sel':'';b.style.background=n?'hsl(164 45% '+(93-22*Math.sqrt(n/size))+'%)':'#f6ece4';
 b.innerHTML=n+'<span>共 '+size+' 种</span>';b.title='第 '+(50+t)+' 次 · '+name;b.setAttribute('aria-pressed',m===x);b.onclick=()=>{seq[t]=m;paint()};grid.append(b)
 })});
 el('result').innerHTML='<b>当前时序　'+seq.join(' ')+'　对全可见　'+label+'</b>　'+(!ws.length?'限定范围内没有胜路':stop?'第 '+stop+' 次后已无获胜延续':'保住了胜路');
 el('first').disabled=!ws.length;
}
function list(){let mode=el('filter').value;items.innerHTML='';data.forEach((r,i)=>{if(mode==='hard'&&!r[5]||mode==='hit'&&!(r[5]&&r[6]!==null&&bit(BigInt('0x'+r[1]),r[6]))||mode==='any'&&r[1]==='0')return;items.add(new Option(r[0],i))})
 if(!items.length){el('filter').value='hard';list();return}load(+items.value)}
items.onchange=()=>load(+items.value);el('filter').onchange=list;
el('next').onclick=()=>{items.selectedIndex=(items.selectedIndex+1)%items.length;items.onchange()};
el('rare').onclick=()=>path(sample[6]);el('actual').onclick=()=>path(sample[3]);el('first').onclick=()=>path(ws[0]);el('reset').onclick=()=>path(0);
el('hold').onclick=()=>{let m=0;seq=seq.map(x=>m|=x);paint()};
if(!data.some(r=>r[5]&&r[6]!==null&&bit(BigInt('0x'+r[1]),r[6])))el('filter').options[1].disabled=true;
list()</script></html>"""
if __name__ == "__main__":
    Path(sys.argv[1]).write_text(
        HTML.replace("DATA", json.dumps(bundle(), ensure_ascii=False)), encoding="utf8"
    )
