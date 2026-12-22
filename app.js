(() => {
'use strict';
const $=i=>document.getElementById(i), W=4000, H=3000, KEY='sabora1';
const COL=['#16181d','#1457d9','#d7261e','#12853f','#8a2bb8','#ffd21f'];
const PW=[11,21,40], HW=[80,120,170];
const PAPER=['سادة','مربعات','سطور'];
const clamp=(v,a,b)=>Math.min(b,Math.max(a,v));
const rid=()=>Math.random().toString(36).slice(2,9).padEnd(7,'0');

/* ---------- board state ---------- */
// stroke: {i:id,p:page,t:0 pen|1 highlighter,c:colour,w:width,o:order,d:[x,y,pressure,...]}
// pages: cur = position of the page on screen, l = page ids in order, m = highest id ever used, so a deleted id never comes back
const MAXP=60,newG=()=>({cur:0,l:[0],m:0,bg:0,t:0});
const normG=g=>{const n=v=>Number.isInteger(v)&&v>=0&&v<1000;let l=Array.isArray(g?.l)?[...new Set(g.l.filter(n))].slice(0,MAXP):Array.from({length:Math.min(MAXP,Math.max(1,g?.cnt|0))},(_,k)=>k);if(!l.length)l=[0];
  return{cur:Math.min(l.length-1,Math.max(0,g?.cur|0)),l,m:Math.max(n(g?.m)?g.m:0,...l),bg:Math.min(2,Math.max(0,g?.bg|0)),t:Number.isFinite(g?.t)?g.t:0}};
let S=new Map(), dead=new Set(), G=newG(), hash=0, order=0;
const hid=s=>{let h=2166136261;for(let k=0;k<s.length;k++)h=Math.imul(h^s.charCodeAt(k),16777619);return h|0};
const put=s=>{if(S.has(s.i))return false;S.set(s.i,s);hash^=hid(s.i);order=Math.max(order,s.o);return true};
const drop=i=>{dead.add(i);if(S.delete(i)){hash^=hid(i);return true}return false};
const pref=(k,v)=>{try{if(v===undefined)return localStorage.getItem(KEY+k);localStorage.setItem(KEY+k,v)}catch{return null}};

/* ---------- saving: first on this device, then in the database ---------- */
let B=null,sb=null,uid=null,dirty=new Set(),gDirty=false,saveT=0,flushT=0,busy=false,saved='ok';
const lkey=b=>KEY+'-'+uid+'-'+b;
const keep=()=>{clearTimeout(saveT);saveT=0;if(B)try{localStorage.setItem(lkey(B),JSON.stringify({s:[...S.values()],x:[...dead].slice(-4000),g:G,q:[...dirty],gq:gDirty}))}catch{}};
const persist=()=>{if(!saveT)saveT=setTimeout(keep,400);if(dirty.size||gDirty)later(1200)};
const later=ms=>{if(!flushT)flushT=setTimeout(()=>{flushT=0;flush()},ms)};
const mark=ids=>{ids.forEach(i=>dirty.add(i));persist()};
async function flush(){
  if(busy||!B||!sb||!(dirty.size||gDirty))return;busy=true;const b=B,ids=[...dirty].slice(0,150),g=gDirty;let bad=null;
  try{
    if(ids.length){const rows=ids.map(i=>{const s=S.get(i);return{board_id:b,id:i,data:s||null,deleted:!s}});
      ({error:bad}=await sb.from('sabora_strokes').upsert(rows));
      if(!bad&&b===B)rows.forEach(q=>{if(q.deleted===!S.has(q.id))dirty.delete(q.id)})}
    if(!bad){({error:bad}=await sb.from('sabora_boards').update({state:G}).eq('id',b));if(!bad&&b===B&&g)gDirty=false}
  }catch(e){bad=e}
  busy=false;saved=bad?'wait':'ok';if(b===B)keep();link();
  if(dirty.size||gDirty)later(bad?6000:300);
}
async function pull(b){
  const all=[];for(let k=0;;k+=1000){const{data,error}=await sb.from('sabora_strokes').select('id,data,deleted').eq('board_id',b).order('id').range(k,k+999);if(error)throw error;all.push(...data);if(data.length<1000)break}
  if(b!==B)return;
  for(const q of all){if(!isId(q.id))continue;if(q.deleted)drop(q.id);else if(!dead.has(q.id)&&!S.has(q.id)&&Array.isArray(q.data?.d)){const s={...clean({...q.data,i:q.id}),d:q.data.d.map(v=>int(v,q.data.t>1?-W:0,W))};if(okPic(s))put(s)}}
  const have=new Set(all.map(q=>q.id));for(const i of S.keys())if(!have.has(i))dirty.add(i);
  const lost=[...new Set([...S.values()].map(s=>s.p))].filter(p=>!G.l.includes(p)).sort((a,b)=>a-b);   // writing whose page is missing from the list gets its page back
  if(lost.length)setG({l:[...G.l,...lost].slice(0,MAXP),m:Math.max(G.m,...lost)});
  redraw();changed();
}

let sel=null,drag=null,typing=null,grp=null,lasso=null,gmove=null,free=null,cut=null,rubPart=false,comp=null,xf=null,snapDot=null;   // the picture being moved (see pictures below)
/* ---------- drawing ---------- */
const board=$('board'),base=$('base').getContext('2d'),top=$('top').getContext('2d');
let sc=1;
function ink(c,s){
  if(s.t>1){drawObj(c,s);return}
  const d=s.d,n=d.length/3;if(!n)return;
  c.save();c.lineCap=c.lineJoin='round';c.strokeStyle=c.fillStyle=COL[s.c]||COL[0];
  if(s.t===1){
    c.globalAlpha=.45;c.globalCompositeOperation='multiply';c.lineWidth=HW[s.w];c.beginPath();c.moveTo(d[0],d[1]);
    if(n===1)c.lineTo(d[0]+1,d[1]);
    for(let k=1;k<n;k++){const a=k*3;if(k<n-1)c.quadraticCurveTo(d[a],d[a+1],(d[a]+d[a+3])/2,(d[a+1]+d[a+4])/2);else c.lineTo(d[a],d[a+1])}
    c.stroke();c.restore();return;
  }
  const lw=p=>PW[s.w]*(.45+p/100*1.1);
  if(n===1){c.beginPath();c.arc(d[0],d[1],lw(d[2])*.7,0,7);c.fill();c.restore();return}
  let x=d[0],y=d[1];
  for(let k=1;k<n;k++){
    const a=k*3,l=k===n-1,ex=l?d[a]:(d[a]+d[a+3])/2,ey=l?d[a+1]:(d[a+1]+d[a+4])/2;
    c.lineWidth=lw(d[a+2]);c.beginPath();c.moveTo(x,y);c.quadraticCurveTo(d[a],d[a+1],ex,ey);c.stroke();x=ex;y=ey;
  }
  c.restore();
}
function paper(c){
  c.fillStyle='#fff';c.fillRect(0,0,W,H);if(!G.bg)return;
  c.strokeStyle='#cfe0ea';c.lineWidth=4;c.beginPath();
  const st=G.bg===1?125:200;
  for(let y=st;y<H;y+=st){c.moveTo(0,y);c.lineTo(W,y)}
  if(G.bg===1)for(let x=st;x<W;x+=st){c.moveTo(x,0);c.lineTo(x,H)}
  c.stroke();
}
const pg=()=>G.l[G.cur];
const isFill=s=>s?.g==='f-fill'||s?.g==='f-brush';
const byOrder=(a,b)=>a.o-b.o||isFill(b)-isFill(a)||(a.z||0)-(b.z||0)||(a.i<b.i?-1:1);   // colours lie under the lines that close them, the newest on top
const onPage=(p=pg())=>[...S.values()].filter(s=>s.p===p&&s!==drag?.s&&s!==typing?.old&&!gmove?.ids.has(s.i)&&!cut?.m.has(s.i)).sort(byOrder);
function paint(c,p){paper(c);onPage(p).forEach(s=>ink(c,s));if(p===undefined||p===pg())cutInk(c)}
let qBase=0,qTop=0;
const redraw=()=>{floatDraw(true);if(!qBase)qBase=requestAnimationFrame(()=>{qBase=0;if(sel&&!S.has(sel)&&!drag){const n=now_(sel);choose(S.has(n)?n:null)}if(grp&&!gmove&&[...grp].some(i=>!S.has(i)))chooseMany([...grp].map(now_).filter(i=>S.has(i)));base.setTransform(sc,0,0,sc,0,0);paint(base);ui()})};
let mine=null,laser=null;const lives=new Map(),spots=new Map();
const redrawTop=()=>{floatDraw();if(!qTop)qTop=requestAnimationFrame(()=>{
  qTop=0;top.setTransform(1,0,0,1,0,0);top.clearRect(0,0,top.canvas.width,top.canvas.height);top.setTransform(sc,0,0,sc,0,0);
  for(const v of lives.values())if(v.s.p===pg())v.s.t>1?overBrush(top,v.s):ink(top,v.s);
  if(mine)ink(top,mine);
  drawSel(top);
  for(const q of [laser,...spots.values()])if(q){top.fillStyle='#ff2a1a44';top.beginPath();top.arc(q[0],q[1],70,0,7);top.fill();top.fillStyle='#ff2a1a';top.beginPath();top.arc(q[0],q[1],28,0,7);top.fill()}
})};
const fl={on:false,key:'',at:0,t:0};
function floatDraw(now){
  if(!fl.on)return;const gap=Date.now()-fl.at;
  if(!now&&gap<35){if(!fl.t)fl.t=setTimeout(()=>{fl.t=0;floatDraw(true)},35-gap);return}
  fl.at=Date.now();const key=hash+'|'+S.size+'|'+pg()+'|'+G.bg,c=fl.c,b=fl.b;
  if(key!==fl.key){fl.key=key;b.setTransform(.5,0,0,.5,0,0);paint(b)}
  c.setTransform(1,0,0,1,0,0);c.drawImage(b.canvas,0,0);c.setTransform(.5,0,0,.5,0,0);
  for(const v of lives.values())if(v.s.p===pg())v.s.t>1?overBrush(c,v.s):ink(c,v.s);
  if(mine)ink(c,mine);
  for(const q of [laser,...spots.values()])if(q){c.fillStyle='#ff2a1a44';c.beginPath();c.arc(q[0],q[1],70,0,7);c.fill();c.fillStyle='#ff2a1a';c.beginPath();c.arc(q[0],q[1],28,0,7);c.fill()}
  if(!document.hidden&&!others.some(pen)){c.fillStyle='#ffd21f';c.fillRect(0,H-330,W,330);c.fillStyle='#1c1700';c.font='700 150px Alexandria,Tahoma,sans-serif';c.textAlign='center';c.textBaseline='middle';c.direction='rtl';c.fillText('التابلت مش متوصل',W/2,H-165)}
  fl.track?.requestFrame?.();
}
function fit(){
  const r=$('stage').getBoundingClientRect(),w=Math.max(40,Math.floor(Math.min(r.width-14,(r.height-22)*W/H))),h=Math.round(w*H/W),dp=Math.min(window.devicePixelRatio||1,2.5);
  board.style.width=w+'px';board.style.height=h+'px';
  for(const c of [base.canvas,top.canvas]){c.width=Math.round(w*dp);c.height=Math.round(h*dp)}
  sc=base.canvas.width/W;
  base.setTransform(sc,0,0,sc,0,0);paint(base);redrawTop();ui();
}
const roStage=new ResizeObserver(fit);roStage.observe($('stage'));

/* ---------- changes, undo ---------- */
let undoS=[],redoS=[];
function addMany(a){a.forEach(s=>{put(s);sendInk(s)});mark(a.map(s=>s.i));redraw();changed()}
function delMany(ids){const gone=ids.map(i=>S.get(i)).filter(Boolean);ids.forEach(drop);sendDel(ids);mark(ids);redraw();changed();return gone}
function changed(){persist();present({h:hash})}
// returns the op that reverses what it did; a brought-back stroke gets a new id, since deleted ids stay deleted
const alias=new Map(),now_=i=>{for(let k=0;k<500&&alias.has(i)&&!S.has(i);k++)i=alias.get(i);return i};
function run(op){
  const back=s=>{const n={...s,i:rid()};alias.set(s.i,n.i);return n};
  if(op.add){const a=op.add.map(back);addMany(a);return{del:a.map(s=>s.i)}}
  if(op.mix){const gone=delMany(op.mix.del.map(now_)),a=op.mix.add.map(back);addMany(a);return{mix:{del:a.map(s=>s.i),add:gone}}}
  if(op.gswap){const cur=op.gswap.ids.map(i=>S.get(now_(i))),n=op.gswap.items.map((s,k)=>{const q={...s,i:rid()};if(cur[k])alias.set(cur[k].i,q.i);if(s.i!==cur[k]?.i)alias.set(s.i,q.i);return q});
    delMany(cur.filter(Boolean).map(s=>s.i));addMany(n);return{gswap:{ids:n.map(s=>s.i),items:cur.map((s,k)=>s||op.gswap.items[k])}}}
  if(op.swap){const i=now_(op.swap.i),old=S.get(i);if(!old)return op;const n={...op.swap.s,i:rid()};alias.set(i,n.i);if(op.swap.s.i!==i)alias.set(op.swap.s.i,n.i);delMany([i]);addMany([n]);return{swap:{i:n.i,s:old}}}
  if(op.pdel!==undefined){const at=G.l.indexOf(op.pdel);if(at<0||G.l.length<2)return op;const items=delMany([...S.values()].filter(s=>s.p===op.pdel).map(s=>s.i)),l=G.l.filter(v=>v!==op.pdel);
    setG({l,cur:G.cur>at||G.cur>=l.length?G.cur-1:G.cur});return{padd:{id:op.pdel,at,items}}}
  if(op.padd){const{id,at,items}=op.padd;if(G.l.length>=MAXP)return op;const l=G.l.filter(v=>v!==id);l.splice(Math.min(at,l.length),0,id);setG({l,cur:l.indexOf(id)});addMany(items.map(back));return{pdel:id}}
  return{add:delMany(op.del.map(now_))};
}
const did=op=>{undoS.push(op);if(undoS.length>200)undoS.shift();redoS=[];ui()};
$('undo').onclick=()=>{if(free){freeBack();return}const o=undoS.pop();if(o)redoS.push(run(o));ui()};
$('redo').onclick=()=>{const o=redoS.pop();if(o)undoS.push(run(o));ui()};
function setG(p){const was=pg();G={...G,...p,t:G.t+1};if(pg()!==was){if(free)freeEnd(false);area=painting=null;choose(null)}gDirty=true;room?.emit('page',G);present({g:G});persist();redraw();redrawTop()}

/* ---------- tools ---------- */
const marker=c=>`<svg viewBox="0 0 34 56"><path d="M14 3h6l2 9H12z" fill="${c}"/><path d="M9 12h16v8H9z" fill="#9aa5a8"/><path d="M7 20h20v36H7z" fill="#f7f9f9"/><path d="M21 20h6v36h-6z" fill="#cfd6d8"/><path d="M7 27h20v7H7z" fill="${c}"/></svg>`;
const TOOLS=[['أسود',0,0],['أزرق',0,1],['أحمر',0,2],['أخضر',0,3],['بنفسجي',0,4],['هايلايتر',1,5],['ممحاة',2,0],['مؤشر',3,0],['حرّك الصور والأشكال',4,0],['شكل',5,0],['نص',6,0],['تحديد',7,0],['تلوين',8,0]];
let tool=0,wid=1,lastInk=0;
const pick=k=>{if(typing)closeText(true);if(free)freeEnd(false);comp=null;if(k!==POT)area=painting=null;tool=k;autoMove=false;if(TOOLS[k][1]!==4)choose(null);if(TOOLS[k][1]<2)lastInk=k;ui()};
$('pens').innerHTML=TOOLS.slice(0,8).map(([n,t,c],k)=>`<button data-k="${k}" title="${n}" aria-label="${n}">${
  t===0?marker(COL[c]):
  t===1?`<svg viewBox="0 0 34 56"><path d="M11 2 23 6v8H11z" fill="#ffd21f"/><path d="M7 14h20v7H7z" fill="#3c4a4d"/><path d="M4 21h26v35H4z" fill="#ffd21f"/><path d="M22 21h8v35h-8z" fill="#e0b000"/></svg>`:
  t===2?`<svg viewBox="0 0 34 56"><path d="M3 6h28v14H3z" fill="#4a5a5e"/><path d="M3 20h28v36H3z" fill="#2f7fb8"/><path d="M24 20h7v36h-7z" fill="#22628f"/></svg>`:
  `<svg viewBox="0 0 34 56"><circle cx="17" cy="9" r="8" fill="#ff2a1a55"/><circle cx="17" cy="9" r="4" fill="#ff2a1a"/><path d="M12 18h10v38H12z" fill="#2c383b"/><path d="M14 28h6v7h-6z" fill="#ff5a3c"/></svg>`}</button>`).join('');
$('wid').innerHTML=[['رفيع',6],['وسط',11],['تخين',18]].map(([n,z],k)=>`<button data-k="${k}" title="${n}" aria-label="خط ${n}"><i style="width:${z}px;height:${z}px"></i></button>`).join('');
$('pens').onclick=e=>{const b=e.target.closest('button');if(!b)return;const k=+b.dataset.k,open=$('rbm').hidden;pick(k);if(k===6){pops(open?'rbm':'');const t=$('tray').getBoundingClientRect(),q=b.getBoundingClientRect();if(open&&t.width>400)$('rbm').style.left=clamp(q.left+q.width/2-t.left-$('rbm').offsetWidth/2,8,t.width-$('rbm').offsetWidth-8)+'px'}else pops()};
$('wid').onclick=e=>{const b=e.target.closest('button');if(b){wid=+b.dataset.k;const s=S.get(sel);if(s?.t===3&&s.w!==wid)change(s,{w:wid});ui()}};
$('prev').onclick=()=>G.cur&&setG({cur:G.cur-1});
$('next').onclick=()=>G.cur<G.l.length-1&&setG({cur:G.cur+1});
// a new page goes right after this one
function addPage(){if(G.l.length>=MAXP){tip('وصلت لآخر عدد صفحات في الدرس. ابدأ درس جديد.');return false}const id=G.m+1,l=[...G.l];l.splice(G.cur+1,0,id);setG({l,m:id,cur:G.cur+1});did({pdel:id});return true}
$('addp').onclick=addPage;
$('bg').onclick=()=>setG({bg:(G.bg+1)%3});
const menu=o=>{if(!o)unsure();$('menu').hidden=!o;$('wipe').setAttribute('aria-expanded',o)};
$('wipe').onclick=()=>{smenu(false);pops();menu($('menu').hidden)};$('w0').onclick=()=>menu(false);
$('w1').onclick=()=>{menu(false);const a=onPage().map(s=>s.i);if(a.length)did({add:delMany(a)});if(TOOLS[tool][1]>1)pick(lastInk)};
$('w3').onclick=()=>{menu(false);const id=pg(),n=G.cur+1;if(G.l.length<2){$('w1').click();tip('دي الصفحة الوحيدة في الدرس، فاتمسح اللي فيها بس.');return}
  did(run({pdel:id}));if(TOOLS[tool][1]>1)pick(lastInk);tip(`صفحة ${n} اتحذفت. لو غلطة، دوس سهم التراجع.`)};
let sureT;const unsure=()=>{clearTimeout(sureT);$('w2').classList.remove('sure');$('w2').textContent='امسح كل الصفحات وابدأ من جديد'};
$('w2').onclick=()=>{if(!$('w2').classList.contains('sure')){$('w2').classList.add('sure');$('w2').textContent='متأكد؟ مفيش رجوع بعدها';sureT=setTimeout(unsure,5000);return}
  unsure();menu(false);delMany([...S.keys()]);undoS=[];redoS=[];setG({cur:0,l:[G.m+1],m:G.m+1});pick(lastInk)};
function ui(){
  document.querySelectorAll('#pens button').forEach((b,k)=>b.setAttribute('aria-pressed',k===tool));
  $('mv').setAttribute('aria-pressed',tool===MOVE);$('shb').setAttribute('aria-pressed',tool===SHAPE);$('txb').setAttribute('aria-pressed',tool===TEXT);$('mq').setAttribute('aria-pressed',tool===LASSO);
  document.querySelectorAll('#wid button').forEach((b,k)=>b.setAttribute('aria-pressed',k===wid));
  $('undo').disabled=!undoS.length&&!free;$('pot').setAttribute('aria-pressed',tool===POT);potBar();freeBar();$('redo').disabled=!redoS.length;
  $('prev').disabled=!G.cur;$('pg').textContent=`${G.cur+1} من ${G.l.length}`;$('next').disabled=G.cur>=G.l.length-1;$('bg').textContent=PAPER[G.bg];
  let any=!!mine||lives.size;if(!any)for(const s of S.values())if(s.p===pg()){any=true;break}
  $('hint').hidden=!!any||!!free;
}

/* ---------- pen input ---------- */
let pid=null,penAt=0,touchAt=0,mode=0,box,rubbed=[],movedAt=0;
const PALM=2500;   // for this long after the pen, a touch is taken for the resting hand
const at=e=>[Math.round(clamp((e.clientX-box.left)/box.width*W,0,W)),Math.round(clamp((e.clientY-box.top)/box.height*H,0,H)),e.pointerType==='pen'?Math.round(clamp(e.pressure,.02,1)*100):50];
function addPt(e){const p=at(e),d=mine.d,n=d.length;if(n&&Math.hypot(p[0]-d[n-3],p[1]-d[n-2])<5)return;if(n<18000)d.push(...p)}
let rubAt=null,kind_='',missed=0,downAt=0;
const scrap=()=>{if(mine)room?.emit('scrap',{i:mine.i});mine=null;laser=null;drag=null;making=null;lasso=null;gmove=null;cut=null;if(free)free.cur=null;if(painting){room?.emit('scrap',{i:painting.i});painting=null}pid=null;redraw();redrawTop()};
function rub(e){  // fills in between two quick moves so nothing is skipped
  const q=at(e),a=rubAt||q,n=Math.ceil(Math.hypot(q[0]-a[0],q[1]-a[1])/40)||1;rubAt=q;
  for(let k=1;k<=n;k++)rubOne(a[0]+(q[0]-a[0])*k/n,a[1]+(q[1]-a[1])*k/n);
}
function rubOne(x,y){
  const R=[40,75,130][wid],hit=[];
  for(const s of S.values()){if(s.p!==pg()||s.t>1)continue;
    const d=s.d,r=R+(s.t?HW:PW)[s.w]/2;
    for(let k=0;k<d.length;k+=3){
      const ax=d[k],ay=d[k+1],m=k+3<d.length,bx=m?d[k+3]:ax,by=m?d[k+4]:ay,vx=bx-ax,vy=by-ay,q=vx*vx+vy*vy,u=q?clamp(((x-ax)*vx+(y-ay)*vy)/q,0,1):0;
      if(Math.hypot(x-ax-u*vx,y-ay-u*vy)<r){hit.push(s.i);break}
    }}
  if(hit.length)rubbed.push(...delMany(hit));
}
board.addEventListener('pointerdown',e=>{
  menu(false);smenu(false);pops();
  if(e.pointerType==='pen')penAt=Date.now();
  if((e.pointerType==='mouse'&&e.button)||(e.pointerType==='touch'&&Date.now()-penAt<PALM))return;
  if(pid!==null){
    if(e.pointerType==='pen'&&kind_==='touch')scrap();              // the hand landed first: drop its mark, the pen writes
    else if(Date.now()-movedAt>1500)up({pointerId:pid});            // the last stroke never got its end: close it
    else return;
  }
  kind_=e.pointerType;movedAt=Date.now();downAt=e.timeStamp;
  e.preventDefault();pid=e.pointerId;try{board.setPointerCapture(pid)}catch{}
  box=board.getBoundingClientRect();
  if(TOOLS[tool][1]===2&&!(e.buttons&32)&&!onPage().some(s=>s.t<2||(rubPart&&isFill(s))))pick(lastInk);   // nothing to erase: write
  if(xf?.wait){const q=at(e);pid=null;xfTap(q);return}
  if(tool===MOVE&&autoMove){const q=at(e);if(gripAt(...q)<0&&!picAt(...q))pick(lastInk)}   // done placing it: write
  if(typing){closeText(true);if(tool!==TEXT){pid=null;return}}
  if(tool===TEXT){const q=at(e);adjusting=gripAt(...q)>=0||(o=>o?.t===4||onLabel(o,...q))(picAt(...q))}
  if(tool===SHAPE)adjusting=gripAt(...at(e))>=0;                                          // a handle of the shape just drawn: fix it; anywhere else: draw another
  const [,t,c]=TOOLS[tool];mode=(tool===SHAPE||tool===TEXT)&&adjusting?4:(e.buttons&32)?2:t;
  if(mode<2){mine={i:rid(),p:pg(),t:mode,c,w:wid,o:++order,d:[]};addPt(e);sendLive();$('hint').hidden=true}
  else if(mode===2){if(rubPart){cut={m:new Map(),path:[],r:CR[wid]};cutStep(e)}else{rubbed=[];rubAt=null;rub(e)}}
  else if(mode===4)grabPic(e);
  else if(mode===5)startShape(e);
  else if(mode===6)textAt=at(e);
  else if(mode===7)startBox(e);
  else if(mode===8){if(brushK)brushDown(e);else potAt=at(e);potMin=true;potBar()}
  else{laser=at(e);present({pt:laser})}
  redrawTop();
});
board.addEventListener('pointermove',e=>{
  if(e.pointerType==='pen')penAt=Date.now();
  if(e.pointerId!==pid)return;movedAt=Date.now();
  const all=(e.getCoalescedEvents?.()||[]).filter(q=>q.timeStamp>=downAt),ev=all.length?all:[e];
  if(mode<2){ev.forEach(addPt);sendLive()}
  else if(mode===2)cut?cutStep(e):rub(e);
  else if(mode===4)gmove?growBox(e):movePic(e);
  else if(mode===8)brushMove(e);
  else if(mode===5)growShape(e);
  else if(mode===6)textAt=at(e);
  else if(mode===7)growBox(e);
  else{laser=at(e);present({pt:laser})}
  redrawTop();
});
const up=e=>{
  if(e.pointerId!==pid)return;pid=null;
  if(mode<2&&mine){const s=mine;mine=null;
    put(s);sendInk(s);mark([s.i]);base.setTransform(sc,0,0,sc,0,0);ink(base,s);changed();did({del:[s.i]})}
  else if(mode===2){const part=!!cut;if(part?cutEnd():rubbed.length){if(!part)did({add:rubbed});missed=0}else if(++missed>1){missed=0;note('الممحاة هي المختارة. اختار لون من تحت عشان تكتب.');setTimeout(()=>{if($('note').textContent.startsWith('الممحاة'))note('')},5000)}}
  else if(mode===3){laser=null;present({pt:null})}
  else if(mode===4)gmove?endBox():dropPic();
  else if(mode===8){if(brushK)brushUp();else if(e.type==='pointerup')paintAt(potAt)}
  else if(mode===5)endShape();
  else if(mode===6){if(e.type==='pointerup')openText(textAt)}
  else if(mode===7)endBox();
  redrawTop();
};
board.addEventListener('pointerup',up);board.addEventListener('lostpointercapture',up);addEventListener('blur',()=>pid!==null&&up({pointerId:pid}));board.addEventListener('pointercancel',up);
board.addEventListener('contextmenu',e=>e.preventDefault());
addEventListener('keydown',e=>{
  if((e.ctrlKey||e.metaKey)&&e.code==='KeyZ'){e.preventDefault();$(e.shiftKey?'redo':'undo').click()}
  else if((e.ctrlKey||e.metaKey)&&e.code==='KeyY'){e.preventDefault();$('redo').click()}
  else if(e.key==='Escape'){menu(false);panel(false);smenu(false);pops();cutOff();comp=null;if(xf)xfOff();if(sel||grp)choose(null)}
});

/* ---------- live link between devices ---------- */
let room=null,pend={},pT=0,pLast=0;
function present(p){
  Object.assign(pend,p);if(pT)return;
  pT=setTimeout(()=>{pT=0;pLast=Date.now();if(!room)return;const q=pend;pend={};room.presence(q)},Math.max(0,60-(Date.now()-pLast)));
}
const TAIL=90;
let liveAt=0;
function sendLive(){const n=mine.d.length/3,s=Math.max(0,n-TAIL),L={i:mine.i,p:mine.p,t:mine.t,c:mine.c,w:mine.w,s,d:mine.d.slice(s*3)};
  if(others.length&&Date.now()-liveAt>60){liveAt=Date.now();room?.emit('live',L)}}
function gotLive(L){
  if(L?.g==='f-brush'&&isId(L.i)&&Array.isArray(L.d)&&!S.has(L.i)&&!dead.has(L.i)){const s={...clean(L),d:L.d.map(v=>int(v,-W,W))};if(okPic(s))lives.set(s.i,{s,at:Date.now()});redrawTop();return}
  if(!L||L.t>1||!isId(L.i)||!Array.isArray(L.d)||S.has(L.i)||dead.has(L.i))return;
  const v=lives.get(L.i)||{s:{...clean({...L,o:0}),d:[]}},st=Math.min(int(L.s,0,6000)*3,v.s.d.length);
  L.d.slice(0,TAIL*3).forEach((z,k)=>v.s.d[st+k]=int(z,0,W));v.at=Date.now();lives.set(L.i,v);$('hint').hidden=true;
}
const delta=d=>d.map((v,k)=>k<3?v:v-d[k-3]), undelta=d=>{const r=[];d.forEach((v,k)=>r.push(k<3?v:v+r[k-3]));return r};
let outQ=[],delQ=[],outT=0;
function sendInk(s){
  if(!room)return;if(s.t>1){outQ.push({...s,k:0,n:1});pump();return}
  const e=delta(s.d),C=600,n=Math.max(1,Math.ceil(e.length/C));
  for(let k=0;k<n;k++)outQ.push({i:s.i,p:s.p,t:s.t,c:s.c,w:s.w,o:s.o,k,n,d:e.slice(k*C,(k+1)*C)});
  pump();
}
function sendDel(ids){if(room){delQ.push(...ids);pump()}}
function pump(){
  if(outT||!room)return;
  if(delQ.length)room.emit('del',{a:delQ.splice(0,250)});
  else if(outQ.length){const a=[];let z=20;while(outQ.length){const l=JSON.stringify(outQ[0]).length+1;if(a.length&&z+l>30000)break;z+=l;a.push(outQ.shift())}room.emit('ink',{a})}
  else return;
  outT=setTimeout(()=>{outT=0;pump()},90);
}
const int=(v,a,b)=>Number.isFinite(v)?clamp(Math.round(v),a,b):a, isId=v=>typeof v==='string'&&/^[a-z0-9]{7}$/.test(v);
const outs=q=>(Array.isArray(q)?q:[]).slice(0,60).filter(Array.isArray).map(a=>{const p=a.slice(0,2400).map(v=>int(v,0,1e4));p.length-=p.length%2;return p}).filter(p=>p.length>5);
const clean=o=>({i:o.i,p:int(o.p,0,999),t:int(o.t,0,4),c:int(o.c,0,isFill(o)?15:5),w:int(o.w,0,2),o:int(o.o,0,1e9),...(o.t===2?{u:o.u}:o.t===3?{g:o.g,f:int(o.f,0,7),...(String(o.g).startsWith('f-')?{q:outs(o.q)}:{}),...(isFill(o)?{z:int(o.z,0,1e6),h:Number.isFinite(o.h)?int(o.h,0,6):3}:{}),...(o.g==='c-1'?{v:int(o.v,0,359),s:int(o.s,1,360)}:{}),...(/^a-[1-4]$/.test(o.g)?{v:int(o.v,0,359),s:int(o.s,1,359),m:int(o.m,0,1),...(o.x&&o.m?{x:words(o.x).replace(/\n/g,' ').slice(0,24)}:{})}:{}),...(/^k-[1-5lv]$/.test(o.g)?{v:int(o.v,0,359),...(isWord(o)?{x:words(o.x).replace(/\n/g,' ').slice(0,24)}:{})}:{}),...(o.g==='f-brush'?{b:int(o.b,1,6),e:int(o.e,1,3e4),l:(Array.isArray(o.l)?o.l:[]).slice(0,1500).map(v=>int(v,-2e5,2e5))}:{})}:o.t===4?{x:words(o.x)}:{}),...(o.t>1&&o.r?{r:Number.isFinite(o.r)?clamp(Math.round(o.r*100)/100,0,359.99):0}:{})});
const okPic=s=>s.t<2||(s.d.length===4&&(s.t===2?isFile(s.u)&&s.d[2]>0&&s.d[3]>0:s.t===4?s.x.trim()&&s.d[2]>0&&s.d[3]>0:okKind(s.g)&&(!isWord(s)||s.x.trim())&&(!s.q||s.q.length>0)&&(!s.l||s.l.length>1)&&s.d[2]>=0&&s.d[3]>=0));
const parts=new Map();
function gotInk(m){
  let full=false,any=false;
  for(const o of Array.isArray(m.data?.a)?m.data.a:[]){
    if(!isId(o?.i)||!Array.isArray(o.d)||dead.has(o.i)||S.has(o.i))continue;
    const n=int(o.n,1,100),k=int(o.k,0,99);let d=o.d;
    if(n>1){const q=parts.get(o.i)||[];q[k]=d;parts.set(o.i,q);let have=0;for(let j=0;j<n;j++)if(q[j])have++;if(have<n)continue;parts.delete(o.i);d=q.slice(0,n).flat()}
    d=d.map(v=>int(v,-W,W));if(!(o.t>1)){d=undelta(d);d.length-=d.length%3}
    const s={...clean(o),d};if(!okPic(s))continue;const last=s.o>order;put(s);lives.delete(s.i);any=true;
    if(s.p===pg()){if(last&&!qBase){base.setTransform(sc,0,0,sc,0,0);ink(base,s);floatDraw(true)}else full=true}
  }
  if(any){if(full)redraw();else ui();redrawTop();changed()}
}
function gotDel(a){let any=false;for(const i of Array.isArray(a)?a:[])if(isId(i)){any=drop(i)||any;lives.delete(i)}if(any){redraw();redrawTop();changed()}}
// repair: devices whose boards differ swap lists of what they have, then send what the other lacks
const lists=new Map();let lastHave=0,diffAt=0;
function sayHave(){
  lastHave=Date.now();const a=[...S.keys()],x=[...dead].slice(-4000),n=Math.max(1,Math.ceil((a.length+x.length)/300)),all=[...a.map(i=>[0,i]),...x.map(i=>[1,i])],g=rid();
  for(let k=0;k<n;k++){const q=all.slice(k*300,(k+1)*300);setTimeout(()=>room?.emit('have',{g,k,n,a:q.filter(v=>!v[0]).map(v=>v[1]),x:q.filter(v=>v[0]).map(v=>v[1])}),k*120)}
}
function gotHave(m){
  const o=m.data||{},n=int(o.n,1,100),q=lists.get(m.peer)?.g===o.g?lists.get(m.peer):{g:o.g,r:[]};
  q.r[int(o.k,0,99)]=o;lists.set(m.peer,q);if(Object.keys(q.r).length<n)return;lists.delete(m.peer);
  const has=new Set(q.r.flatMap(v=>Array.isArray(v.a)?v.a:[])),gone=q.r.flatMap(v=>Array.isArray(v.x)?v.x:[]);
  gotDel(gone);
  for(const s of S.values())if(!has.has(s.i))sendInk(s);
  const kill=[...has].filter(i=>dead.has(i));if(kill.length)sendDel(kill);
}
let others=[];
function gotG(g){
  if(g&&Number.isFinite(g.t)&&(g.t>G.t||(g.t===G.t&&JSON.stringify(g)>JSON.stringify(G)))){
    const was=pg();G=normG(g);if(pg()!==was)choose(null);present({g:G});persist();redraw()}
}
const VER=13;let oldSaid=false;
function gotPeers(all){
  if(all.some(p=>p.presence.v_&&p.presence.v_!==MYV))checkNew(true);          // the other device has another version: look now
  if(!oldSaid&&all.some(p=>(p.presence.ver||(p.sameTab||!p.presence.r?VER:1))>VER)){oldSaid=true;note('فيه تحديث جديد. أعد فتح الصفحة هنا.')}
  if(!oldSaid&&all.some(p=>!p.sameTab&&p.presence.r&&(p.presence.ver||1)<VER)){oldSaid=true;note('الجهاز التاني فاتح نسخة قديمة. أعد فتح الصفحة عليه.')}
  others=all.filter(p=>!p.sameTab&&p.presence.b===B&&B);const ids=new Set(others.map(p=>p.peer));
  for(const k of spots.keys())if(!ids.has(k))spots.delete(k);
  for(const p of others){
    const q=p.presence||{},g=q.g;
    gotG(g);
    if(Array.isArray(q.pt))spots.set(p.peer,[int(q.pt[0],0,W),int(q.pt[1],0,H)]);else spots.delete(p.peer);
  }
  redrawTop();link();
}
const pen=p=>p.presence.r==='tab';
function link(){
  const t=others.some(pen),l=others.some(p=>p.presence.r==='lap'),on=others.length>0,net=!!room?.up();
  $('status').className=on&&net?'on':'';
  $('status').textContent=(!net?(navigator.onLine?'بيوصّل…':'مفيش إنترنت'):on?(role==='tab'?(l?'اللابتوب متوصل':'جهاز تاني متوصل'):(t?'التابلت متوصل':'جهاز تاني متوصل')):role==='tab'?'ادخل بنفس الحساب على اللابتوب':'ادخل بنفس الحساب على التابلت')+(saved==='wait'?' · الحفظ مستني النت':'');
  const v=others.map(p=>p.presence.v).find(Boolean);$('rem').hidden=!(role==='tab'&&v);
  if(v){
    const m=v.k==='vid',c=int(v.c,1,99);$('rf').hidden=c<2;$('rf').textContent=`ملف ${int(v.i,0,98)+1} من ${c}`;
    document.querySelectorAll('.rv').forEach(b=>b.hidden=!m);document.querySelectorAll('.rs').forEach(b=>b.hidden=!['pdf','html','txt'].includes(v.k));
    $('rt').hidden=!m&&v.k!=='pdf';$('rp').textContent=v.p?'شغّل':'وقّف';
    $('rt').textContent=m?`${clock(v.t)} / ${clock(v.d)}`:`${int(v.t,1,9999)} / ${int(v.d,1,9999)}`;
  }
}
const clock=s=>{s=int(s,0,86399);const m=s/60|0;return m+':'+String(s%60).padStart(2,'0')};
setInterval(()=>{
  let ch=false;for(const[i,v]of lives)if(Date.now()-v.at>5000){lives.delete(i);ch=true}
  if(ch)redrawTop();
  if(fl.on)floatDraw(true);
  if(!room?.up()||document.hidden||pid!==null||outQ.length||delQ.length)return;
  const diff=others.some(p=>Number.isFinite(p.presence?.h)&&p.presence.h!==hash);
  if(!diff)diffAt=0;else if(!diffAt)diffAt=Date.now();else if(Date.now()-diffAt>900&&Date.now()-lastHave>5000)sayHave();
},500);

/* ---------- laptop / tablet, layout ---------- */
let role=pref('role')||(/Android|iPad|iPhone/.test(navigator.userAgent)||matchMedia('(pointer:coarse)').matches&&!matchMedia('(any-pointer:fine) and (hover:hover)').matches?'tab':'lap'),lay=pref('lay')||'both',split=+pref('split')||50;
function layout(){
  document.body.classList.toggle('tab',role==='tab');$('main').classList.toggle('solo',role==='tab'||lay==='board');
  $('rLap').setAttribute('aria-pressed',role==='lap');$('rTab').setAttribute('aria-pressed',role==='tab');
  $('mBoth').setAttribute('aria-pressed',lay==='both');$('mBoard').setAttribute('aria-pressed',lay==='board');document.body.classList.toggle('notray',role==='lap'&&pref('tray')==='0');
  $('main').style.setProperty('--a',split+'fr');$('main').style.setProperty('--b',100-split+'fr');
  if(role==='tab'||lay==='board')docs.forEach(hush);
  present({r:role});share();link();
}
let docs=[],act=-1;
const setRole=r=>{role=r;pref('role',r);layout();if(r==='lap'&&B)restore(B,lessons.find(l=>l.id===B)?.files)},setLay=l=>{lay=l;pref('lay',l);layout()};
$('rLap').onclick=()=>setRole('lap');$('rTab').onclick=()=>setRole('tab');$('mBoth').onclick=()=>setLay('both');$('mBoard').onclick=()=>setLay('board');
const setSplit=v=>{split=clamp(Math.round(v),25,75);pref('split',split);$('main').style.setProperty('--a',split+'fr');$('main').style.setProperty('--b',100-split+'fr')};
$('split').onpointerdown=e=>{e.preventDefault();$('split').setPointerCapture(e.pointerId)};
$('split').onpointermove=e=>{if($('split').hasPointerCapture(e.pointerId)){const r=$('main').getBoundingClientRect();setSplit((r.right-e.clientX)/r.width*100)}};
$('split').onkeydown=e=>{if(e.key==='ArrowLeft')setSplit(split+3);if(e.key==='ArrowRight')setSplit(split-3)};
$('full').onclick=()=>{const p=document.body.requestFullscreen?.();p?.catch?.(()=>{$('full').textContent='الشاشة الكاملة مش متاحة هنا'})};

/* ---------- lesson files ---------- */
const hush=d=>{d.v?.pause();if(d.yt&&!d.yt.p&&d.frame)ytSay(d,'pauseVideo')};
let sayT;const say=t=>{clearTimeout(sayT);$('msg').textContent=t;$('msg').hidden=!t;if(t)sayT=setTimeout(say,12000,'')};
function kind(f){const n=f.name.toLowerCase(),t=f.type||'';
  if(/^(video|audio)\//.test(t)||/\.(mp4|webm|mov|m4v|mkv|ogv|mp3|wav|m4a)$/.test(n))return'vid';
  if(t==='application/pdf'||n.endsWith('.pdf'))return'pdf';
  if(/\.x?html?$/.test(n)||t==='text/html')return'html';
  if(t.startsWith('image/'))return'img';
  if(t.startsWith('text/')||/\.(txt|md|csv)$/.test(n))return'txt'}
async function openFiles(fs,hs=[]){
  say('');
  for(const [n,f] of fs.entries()){
    const k=kind(f);if(!k){say(`«${f.name}» بيتفتح ببرنامجه هو. افتحه عادي على اللابتوب وخلّي السبورة جنبه.`);continue}
    const d=addDoc(f.name,k),h=await hs[n];d.byHand=!h;if(h)hdo('put',h,d.id).catch(()=>{d.byHand=true});
    show(docs.length-1);await fill(d,f);share();
  }
}
const seeTab=()=>document.querySelector('#tl .on')?.scrollIntoView({block:'nearest',inline:'nearest'});   // the open file's tab stays in view
const roTabs=new ResizeObserver(seeTab);roTabs.observe($('tl'));
$('tl').addEventListener('wheel',e=>{if(e.deltaY&&!e.deltaX){e.preventDefault();$('tl').scrollLeft-=e.deltaY}},{passive:false});
const media=(d,f,tag)=>{const m=document.createElement(tag);m.src=d.url=URL.createObjectURL(f);d.el.append(m);return m};
const OPEN={
  vid:(d,f)=>new Promise((ok,no)=>{const v=d.v=media(d,f,'video');v.controls=true;v.playsInline=true;v.onloadedmetadata=ok;v.onerror=no;
    for(const n of['play','pause','seeked','ended'])v.addEventListener(n,share);
    v.addEventListener('timeupdate',()=>{if(Date.now()-vAt>900){vAt=Date.now();share()}})}),
  img:(d,f)=>new Promise((ok,no)=>{const m=media(d,f,'img');m.alt=f.name;m.onload=ok;m.onerror=no}),
  txt:async(d,f)=>{const q=document.createElement('pre');q.dir='auto';q.textContent=await f.text();d.el.append(q)},
  // the file runs in its own locked frame; the added line lets the tablet scroll it
  html:async(d,f)=>{const q=d.frame=document.createElement('iframe');q.title=f.name;q.setAttribute('sandbox','allow-scripts allow-forms');
    const t=await f.text(),k=t.search(/<head[^>]*>/i);q.srcdoc=k<0?t+HOOK:t.slice(0,k)+t.slice(k).replace(/<head[^>]*>/i,m=>m+HOOK);d.el.append(q)},
  pdf:openPdf};
const PDFJS='vendor/';let pdfLib;
const getPdf=()=>pdfLib||=new Promise((ok,no)=>{const q=document.createElement('script');q.src=PDFJS+'pdf.min.js';q.onload=()=>{pdfjsLib.GlobalWorkerOptions.workerSrc=PDFJS+'pdf.worker.min.js';ok(pdfjsLib)};q.onerror=()=>{pdfLib=null;no(Error('lib'))};document.head.append(q)});
async function openPdf(d,f){
  const w=document.createElement('p');w.className='load';w.textContent='بيفتح الملف…';d.el.append(w);
  const lib=await getPdf(),pdf=d.pdf=await lib.getDocument({data:await f.arrayBuffer(),isEvalSupported:false}).promise;
  const v=(await pdf.getPage(1)).getViewport({scale:1});d.n=pdf.numPages;w.remove();
  d.pages=Array.from({length:d.n},(_,k)=>{const q=document.createElement('div');q.className='pp';q.style.aspectRatio=v.width+'/'+v.height;q.n=k+1;d.el.append(q);return q});
  d.io=new IntersectionObserver(es=>es.forEach(e=>{e.target.near=e.isIntersecting;if(e.isIntersecting)drawPage(d,e.target);else{e.target.replaceChildren();e.target.w=0}}),{root:d.el,rootMargin:'800px 0px'});
  d.pages.forEach(q=>d.io.observe(q));
  let t;d.ro=new ResizeObserver(()=>{clearTimeout(t);t=setTimeout(()=>d.pages.forEach(q=>q.near&&drawPage(d,q)),150)});d.ro.observe(d.pages[0]);
  d.el.addEventListener('scroll',()=>{const y=d.el.scrollTop+d.el.clientHeight*.4;let n=d.pages.findIndex(q=>q.offsetTop+q.offsetHeight>y)+1||d.n;if(n!==d.p){d.p=n;share()}},{passive:true});
}
async function drawPage(d,q){
  const w=Math.min(Math.round(q.clientWidth*Math.min(devicePixelRatio||1,2)),3200);if(!w||q.w===w)return;q.w=w;
  try{const pg=await d.pdf.getPage(q.n),b=pg.getViewport({scale:1}),v=pg.getViewport({scale:w/b.width}),c=document.createElement('canvas');
    c.width=Math.round(v.width);c.height=Math.round(v.height);q.style.aspectRatio=b.width+'/'+b.height;
    await pg.render({canvasContext:c.getContext('2d'),viewport:v}).promise;if(q.w===w)q.replaceChildren(c)}catch{if(q.w===w)q.w=0}
}
function show(i){
  act=docs.length?clamp(i,0,docs.length-1):-1;const any=act>=0;
  docs.forEach((d,k)=>{d.el.hidden=k!==act;if(k!==act)hush(d)});
  $('drop').hidden=any;$('docs').hidden=$('tabs').hidden=!any;
  $('tl').replaceChildren();$('snap').hidden=!any;
  docs.forEach((d,k)=>{const t=document.createElement('div'),a=document.createElement('button'),x=document.createElement('button');
    t.className=k===act?'on':'';a.className='nm';a.dir='auto';a.textContent=a.title=d.f;a.onclick=()=>show(k);x.className='x';x.textContent='×';x.setAttribute('aria-label','اقفل '+d.f);x.onclick=()=>close(k);
    t.append(a,x);$('tl').append(t);});requestAnimationFrame(seeTab);
  $('zoom').hidden=!any||docs[act].wait||!['pdf','img'].includes(docs[act].k);if(any)settle(docs[act]);share();
}
function close(i){const d=docs[i];if(!d)return;d.io?.disconnect();d.ro?.disconnect();d.pdf?.destroy();d.v?.pause();d.st?.getTracks().forEach(t=>t.stop());if(d.url)URL.revokeObjectURL(d.url);d.el.remove();docs.splice(i,1);if(filesFor===B&&!d.link)hdo('delete',d.id).catch(()=>{});show(i<act?act-1:act)}
const zoom=k=>{const d=docs[act];if(!d)return;const y=d.el.scrollTop/(d.el.scrollHeight||1);d.z=clamp(d.z*k,.5,4);d.el.style.setProperty('--z',d.z);d.el.scrollTop=y*d.el.scrollHeight;share()};
$('zi').onclick=()=>zoom(1.25);$('zo').onclick=()=>zoom(.8);
$('pick').onclick=$('add').onclick=()=>pickFiles();
/* ---------- links and media inside an opened web page that point to files on the laptop ---------- */
// the page cannot reach the laptop's files, so it asks here; the folder the person allows once is kept and used again
const HOOK='<script>(()=>{const ask=m=>parent.postMessage({sab:m},"*"),far=u=>/^(https?:|data:|blob:|mailto:|tel:|javascript:|about:)/i.test(u),ids=new Map();let n=0;'
 +'document.addEventListener("click",e=>{const a=e.target.closest&&e.target.closest("a[href]");if(!a)return;const h=a.getAttribute("href").trim();if(!h||h[0]==="#"||/^(javascript|mailto|tel):/i.test(h))return;e.preventDefault();ask({open:h})},true);'
 +'window.open=u=>{if(u)ask({open:String(u)});return null};'
 +'const fix=()=>{for(const el of document.querySelectorAll("video[src],audio[src],source[src],img[src],embed[src],track[src],video[poster]")){for(const at of["src","poster"]){const v=(el.getAttribute(at)||"").trim();if(!v||far(v)||el["sab_"+at])continue;el["sab_"+at]=1;const i=++n;ids.set(i,[el,at]);ask({file:v,id:i})}}};'
 +'addEventListener("message",e=>{const m=e.data;if(m&&m.sabora)scrollBy({top:innerHeight*.8*m.sabora,behavior:"smooth"});if(m&&m.sabFile&&ids.has(m.sabFile)){const [el,at]=ids.get(m.sabFile);el.setAttribute(at,URL.createObjectURL(m.f));const p=el.tagName==="SOURCE"||el.tagName==="TRACK"?el.parentElement:null;if(p&&p.load)p.load()}});'
 +'fix();document.addEventListener("DOMContentLoaded",fix);new MutationObserver(fix).observe(document.documentElement,{subtree:true,childList:true,attributes:true,attributeFilter:["src","poster"]})})()<\/script>';
const pathOf_=h=>{let p=h.split(/[?#]/)[0].replace(/\\/g,'/');try{p=decodeURIComponent(p)}catch{}const abs=/^file:/i.test(p)||/^[a-z]:\//i.test(p)||p.startsWith('/');p=p.replace(/^file:\/*/i,'').replace(/^[a-z]:\//i,'').replace(/^\/+/,'');return{abs,segs:p.split('/').filter(q=>q&&q!=='.')}};
async function walk(dir,segs){
  let h=dir;for(let k=0;k<segs.length-1;k++)h=await h.getDirectoryHandle(segs[k]);return h.getFileHandle(segs[segs.length-1]);
}
async function findLocal(d,raw){                       // null: no folder yet; false: not in it
  const p=pathOf_(raw),place=await folderFor(d,false);if(!place)return null;const {dir,base}=place;
  if(!p.segs.length)return false;
  if(!p.abs){const s=[...base];for(const q of p.segs){if(q==='..'){if(!s.length)return false;s.pop()}else s.push(q)}try{return await walk(dir,s)}catch{return false}}
  for(let k=0;k<p.segs.length;k++){try{return await walk(dir,p.segs.slice(k))}catch{}}        // a full path: the part of it that is inside the allowed folder
  return false;
}
function folderFor(d,pick){return d.finding||=findFolder(d,pick).finally(()=>{d.finding=null})}
async function findFolder(d,pick){
  if(d.dir&&(await d.dir.queryPermission({mode:'read'}))==='granted')return{dir:d.dir,base:d.base};
  let h=null;try{h=await hdo('get',d.id)}catch{}
  const act_=()=>navigator.userActivation?.isActive;
  let dirs=[];try{dirs=(await hdo('get','dirs'))||[]}catch{}
  for(const q of dirs){let ok=await q.queryPermission({mode:'read'}).catch(()=>'denied');if(ok==='prompt'&&act_())ok=await q.requestPermission({mode:'read'}).catch(()=>'denied');if(ok!=='granted')continue;
    const r=h?await q.resolve(h).catch(()=>null):null;if(r){d.dir=q;d.base=r.slice(0,-1);return{dir:q,base:d.base}}}
  if(!pick&&!act_())return null;if(!window.showDirectoryPicker)return null;
  let q;try{q=await showDirectoryPicker({id:'sabora-lesson',mode:'read',...(h?{startIn:h}:{})})}catch{return null}
  const r=h?await q.resolve(h).catch(()=>null):null;d.dir=q;d.base=r?r.slice(0,-1):[];
  dirs=[q,...dirs.filter(z=>z.name!==q.name)].slice(0,20);hdo('put',dirs,'dirs').catch(()=>{});return{dir:q,base:d.base};
}
function askFolder(d,miss){
  d.el.querySelector('.ask')?.remove();const b=document.createElement('div'),p=document.createElement('p');b.className='ask';
  p.textContent=miss?`«${miss}» مش جوه الفولدر اللي اخترته. لو هو في فولدر أكبر، اختار الفولدر الأكبر اللي فيه الصفحة والملف مع بعض.`:'الصفحة دي فيها روابط لملفات على اللابتوب. اسمح للسبورة تفتح الفولدر اللي فيه الصفحة، مرة واحدة بس.';
  b.append(p,btn('اختار الفولدر','',async()=>{const ok=await folderFor(d,true);if(!ok)return;b.remove();const w=d.waiting||[];d.waiting=[];for(const m of w)await fromPage(d,m)}),btn('مش دلوقتي','lite',()=>{b.remove();d.waiting=[]}));
  d.el.prepend(b);
}
async function fromPage(d,m){
  if(typeof m.open==='string'){
    const h=m.open.trim().slice(0,3000);if(/^https?:\/\//i.test(h)){openLink(h);return}if(/^www\./i.test(h)){openLink('https://'+h);return}
    const fh=await findLocal(d,h);
    if(fh===null){(d.waiting||=[]).push(m);askFolder(d);return}
    if(!fh){d.dir=null;d.waiting=[m];askFolder(d,pathOf_(h).segs.pop()||h);return}
    const f=await fh.getFile();if(!kind(f)){say(`«${f.name}» نوعه ما بيتفتحش في المتصفح. افتحه ببرنامجه على اللابتوب وخلّي السبورة جنبه.`);return}
    const i=docs.findIndex(q=>q.f===f.name&&!q.wait);if(i>=0){show(i);return}       // already open: go to it
    await openFiles([f],[fh]);return;
  }
  if(typeof m.file==='string'&&Number.isInteger(m.id)){
    const fh=await findLocal(d,m.file);if(fh===null){(d.waiting||=[]).push(m);askFolder(d);return}if(!fh)return;
    d.frame?.contentWindow?.postMessage({sabFile:m.id,f:await fh.getFile()},'*');
  }
}
addEventListener('message',e=>{const m=e.data?.sab;if(!m||typeof m!=='object')return;const d=docs.find(q=>q.k==='html'&&q.frame&&q.frame.contentWindow===e.source);if(d)fromPage(d,m).catch(()=>say('ما قدرتش أفتح الرابط ده.'))});

/* links */
const addDoc=(f,k)=>{const el=document.createElement('div');el.className='doc '+k;el.tabIndex=0;$('docs').append(el);const d={id:rid(),f,k,el,z:1,p:1,n:1};docs.push(d);return d};
const ytId=u=>{const h=u.hostname.replace(/^(www|m|music)\./,'');const i=h==='youtu.be'?u.pathname.slice(1):h==='youtube.com'?(u.searchParams.get('v')||(u.pathname.match(/^\/(?:shorts|embed|live)\/([^/]+)/)||[])[1]):'';return /^[\w-]{11}$/.test(i||'')?i:''};
const ytSay=(d,func,args=[])=>d.frame.contentWindow?.postMessage(JSON.stringify({event:'command',func,args}),'https://www.youtube-nocookie.com');
function openLink(x){
  x=x.trim();if(!/^https?:\/\//i.test(x))x='https://'+x;let u;try{u=new URL(x)}catch{}
  if(!u||!u.hostname.includes('.')){say('الرابط ده مش مظبوط. انسخه من المتصفح والصقه هنا.');return}
  say('');linkForm(false);const id=ytId(u),d=addDoc(id?'يوتيوب':u.hostname.replace(/^www\./,''),id?'yt':'web');d.link=u.href;loadLink(d);show(docs.length-1);
  if(!id)say('لو الموقع ظهر فاضي يبقى مانع فتحه هنا. افتحه في نافذة عادية ودوس «عوّم السبورة».');
}
function loadLink(d){
  const u=new URL(d.link),id=d.k==='yt'?ytId(u):'',q=d.frame=document.createElement('iframe');
  q.title=d.f;q.allow='autoplay; encrypted-media; fullscreen; picture-in-picture';q.referrerPolicy='strict-origin-when-cross-origin';
  if(id){const t=d.want?.t||0;d.want=null;d.yt={p:1,t,d:0};q.src='https://www.youtube-nocookie.com/embed/'+id+'?enablejsapi=1&rel=0&playsinline=1'+(t>3?'&start='+(t-2):'')+'&origin='+encodeURIComponent(location.origin);
    q.onload=()=>q.contentWindow.postMessage(JSON.stringify({event:'listening',id:1}),'https://www.youtube-nocookie.com')}
  else q.src=u.protocol==='http:'?u.href.replace('http:','https:'):u.href;
  d.el.replaceChildren(q);
}
addEventListener('message',e=>{if(e.origin!=='https://www.youtube-nocookie.com')return;const d=docs.find(q=>q.yt&&q.frame.contentWindow===e.source);if(!d)return;
  let m;try{m=JSON.parse(e.data)}catch{return}const i=m?.info;if(!i||typeof i!=='object')return;const was=d.yt.p;
  if(Number.isFinite(i.playerState))d.yt.p=i.playerState===1||i.playerState===3?0:1;if(Number.isFinite(i.currentTime))d.yt.t=i.currentTime;if(Number.isFinite(i.duration))d.yt.d=i.duration;
  if(was!==d.yt.p||Date.now()-vAt>900){vAt=Date.now();share()}});
const linkForm=o=>{$('lf').hidden=!o;if(o){$('url').value='';$('url').focus()}};
$('lnk').onclick=$('add2').onclick=()=>linkForm($('lf').hidden);$('lx').onclick=()=>linkForm(false);
$('lf').onsubmit=e=>{e.preventDefault();if($('url').value.trim())openLink($('url').value)};
/* a live picture of any open window */
$('cap').hidden=!navigator.mediaDevices?.getDisplayMedia||/Android|iPhone|iPad/.test(navigator.userAgent);
$('cap').onclick=async()=>{let st;try{st=await navigator.mediaDevices.getDisplayMedia({video:true,audio:false})}catch{return}
  const d=addDoc('برنامج مفتوح','scr'),v=document.createElement('video');d.st=st;v.srcObject=st;v.muted=v.autoplay=v.playsInline=true;d.el.append(v);show(docs.length-1);say('ده عرض للمشاهدة بس. اتحكم في البرنامج من نافذته الأصلية، أو دوس «عوّم السبورة» واشتغل عليه مباشرة.');
  st.getVideoTracks()[0].onended=()=>{const i=docs.indexOf(d);if(i>=0)close(i)}};
$('file').onchange=e=>{openFiles([...e.target.files]);e.target.value=''};
const vb=$('vbox');
vb.ondragover=e=>{e.preventDefault();vb.classList.add('over')};vb.ondragleave=()=>vb.classList.remove('over');
vb.ondrop=e=>{e.preventDefault();vb.classList.remove('over');const fs=[...e.dataTransfer.files],hs=[...e.dataTransfer.items].filter(q=>q.kind==='file').map(q=>q.getAsFileSystemHandle?.().catch(()=>null));openFiles(fs,hs.length===fs.length?hs:[])};
let vAt=0;
function share(){
  noteFiles();const d=docs[act];if(role!=='lap'||lay!=='both'||!d){present({v:null});return}
  if(d.wait){present({v:{k:'wait',i:act,c:docs.length,p:1,t:0,d:0}});return}
  const v=d.v;if(d.yt){present({v:{k:'vid',i:act,c:docs.length,p:d.yt.p,t:d.yt.t|0,d:d.yt.d|0}});return}
  present({v:{k:d.k,i:act,c:docs.length,p:v&&!v.paused?0:1,t:v?v.currentTime|0:d.p,d:v?(Number.isFinite(v.duration)?v.duration|0:0):d.n}});
}
function remote(a){
  const d=docs[act];if(role!=='lap'||lay!=='both'||!d)return;const v=d.v,s=a==='down'?1:a==='up'?-1:0;
  if(a==='file')show((act+1)%docs.length);
  else if(a==='snap'){if(own(d)||tabV)snap();else{room?.emit('say',{k:'snap'});tip('دوس «لقطة» هنا على اللابتوب أول مرة، عشان المتصفح ياخد موافقتك.')}}
  else if(d.yt){if(a==='toggle')ytSay(d,d.yt.p?'playVideo':'pauseVideo');if(a==='back'||a==='fwd')ytSay(d,'seekTo',[Math.max(0,d.yt.t+(a==='fwd'?10:-10)),true])}
  else if(v){if(a==='toggle')v.paused?v.play().catch(()=>{}):v.pause();if(a==='back')v.currentTime=Math.max(0,v.currentTime-10);if(a==='fwd')v.currentTime=Math.min(v.duration||0,v.currentTime+10)}
  else if(s&&d.frame)d.frame.contentWindow.postMessage({sabora:s},'*');
  else if(s)d.el.scrollBy({top:d.el.clientHeight*.8*s,behavior:'smooth'});
}
$('rem').onclick=e=>{const a=e.target.closest('button')?.dataset.v;if(a)room?.emit('vid',{a})};
const tray=h=>{document.body.classList.toggle('notray',h&&role==='lap');$('tools').textContent=h?'أظهر الأدوات':'اخفي الأدوات';$('tools').setAttribute('aria-pressed',h)};
let hideT=pref('tray')==='0';$('tools').onclick=()=>{hideT=!hideT;pref('tray',hideT?'0':'1');tray(hideT)};

/* ---------- floating board ---------- */
let noteT;const note=t=>{clearTimeout(noteT);$('note').textContent=t;$('note').hidden=!t;if(t)noteT=setTimeout(()=>note(''),12000)},fv=$('fv');
const floatLab=()=>{$('float').textContent=fl.on?'رجّع السبورة':'عوّم السبورة';$('float').setAttribute('aria-pressed',fl.on);beHidden()};
const beHidden=()=>present({fl:fl.on||document.hidden?1:null});document.addEventListener('visibilitychange',beHidden);
const dpip=window.documentPictureInPicture;let fw=null;
const floatOff=()=>{fl.on=false;fw=null;floatLab();note('')};
$('float').onclick=async()=>{
  if(fw){fw.close();return}
  if(document.pictureInPictureElement){document.exitPictureInPicture().catch(()=>{});return}
  note('');
  if(!fl.c){const mk=()=>{const c=document.createElement('canvas');c.width=W/2;c.height=H/2;return c.getContext('2d')};fl.c=mk();fl.b=mk()}
  const on=()=>{fl.on=true;fl.key='';floatDraw(true);floatLab();note('السبورة عايمة فوق كل النوافذ. كبّرها من أي ركن، وسيب الصفحة دي مفتوحة ورا البرامج.');setTimeout(()=>{if(fl.on)note('')},9000)};
  try{
    if(dpip){
      fw=await dpip.requestWindow({width:640,height:480});const c=fl.c.canvas;
      fw.document.documentElement.dir='rtl';fw.document.title=$('ttl').textContent;fw.document.body.style.cssText='margin:0;height:100vh;background:#12404a;display:grid;place-items:center;overflow:hidden';
      c.style.cssText='width:100%;height:100vh;object-fit:contain;display:block';fw.document.body.append(c);fw.addEventListener('pagehide',floatOff);on();return;
    }
    if(!fl.track){const st=fl.c.canvas.captureStream(30);fl.track=st.getVideoTracks()[0];fv.srcObject=st}
    fl.on=true;fl.key='';floatDraw(true);await fv.play();await fv.requestPictureInPicture();on();
  }catch(e){floatOff();note('النافذة العايمة مش متاحة في المتصفح ده. جرّب كروم أو إيدج، أو قسّم الشاشة بزرار ويندوز مع السهم.')}
};
fv.addEventListener('leavepictureinpicture',floatOff);
fv.addEventListener('pause',()=>{if(fl.on&&!fw)fv.play().catch(()=>{})});

const btn=(t,c,f)=>{const b=document.createElement('button');b.type='button';b.textContent=t;b.className=c;b.onclick=f;return b};
/* ---------- pictures on the board ---------- */
// a picture is a stroke of type 2: d=[x,y,width,height], u=file id. The file itself is in private storage and in this device's cache.
const imgs=new Map(),IMGC='sabora-img';let upQ=[];
const upath=u=>uid+'/'+B+'/'+u, ckey=u=>location.origin+'/sabora-img/'+upath(u);
const isFile=v=>typeof v==='string'&&/^[a-z0-9]{7,14}$/.test(v);
const decode=async b=>window.createImageBitmap?createImageBitmap(b):new Promise((ok,no)=>{const m=new Image();m.onload=()=>ok(m);m.onerror=no;m.src=URL.createObjectURL(b)});
const shown=()=>{fl.key='';redraw();redrawTop()};
function getImg(u){
  let q=imgs.get(u);if(q)return q;
  q={pic:null,bad:false};imgs.set(u,q);const b=B,path=upath(u),key=ckey(u);
  q.ready=(async()=>{
    try{const hit=await(await caches.open(IMGC)).match(key);if(hit){q.pic=await decode(await hit.blob());shown();return}}catch{}
    for(let k=0;k<12&&b===B&&sb;k++){                 // the other device may still be sending it
      const{data}=await sb.storage.from('sabora').download(path).catch(()=>({}));
      if(data){q.pic=await decode(data);try{(await caches.open(IMGC)).put(key,new Response(data))}catch{}if(b===B)shown();return}
      await new Promise(r=>setTimeout(r,Math.min(1200*(k+1),8000)));
    }
    q.bad=true;if(b===B)imgs.delete(u);
  })();
  return q;
}
function drawPic(c,s){
  const [x,y,w,h]=s.d,q=getImg(s.u);
  if(q.pic)c.drawImage(q.pic,x,y,w,h);
  else{c.fillStyle='#e9eeef';c.fillRect(x,y,w,h);c.fillStyle='#5b6d70';c.font='90px Alexandria,Tahoma,sans-serif';c.textAlign='center';c.textBaseline='middle';c.fillText('الصورة بتتحمّل…',x+w/2,y+h/2)}
}
const upSave=()=>{try{localStorage.setItem(KEY+'-up-'+uid,JSON.stringify(upQ))}catch{}};
let upBusy=false;
async function sendFiles(){
  if(upBusy||!sb||!uid)return;upBusy=true;
  while(upQ.length){
    const path=upQ[0];let blob=null;try{blob=await(await(await caches.open(IMGC)).match(location.origin+'/sabora-img/'+path))?.blob()}catch{}
    if(blob){const{error}=await sb.storage.from('sabora').upload(path,blob,{contentType:blob.type,upsert:true}).catch(e=>({error:e}));
      if(error&&!(error.statusCode>=400&&error.statusCode<500&&error.statusCode!=429)){setTimeout(sendFiles,7000);break}}
    upQ.shift();upSave();
  }
  upBusy=false;
}
// the free rectangle on this page that shows a picture of this shape largest (right and top first), on a 100-unit grid
function findSpot(ratio,capW=2500,capH=1650){
  const C=100,nx=W/C,ny=H/C,full=Array.from({length:ny},()=>new Uint8Array(nx)),M=50,
    fill_=(x,y,r,t)=>{for(let b=Math.max(0,Math.floor((y-M)/C));b<Math.min(ny,Math.ceil((t+M)/C));b++)for(let a=Math.max(0,Math.floor((x-M)/C));a<Math.min(nx,Math.ceil((r+M)/C));a++)full[b][a]=1};
  for(const s of onPage()){if(s.t>1){const b=spread(s.d,s.r);fill_(b[0],b[1],b[0]+b[2],b[1]+b[3]);continue}
    for(let k=0;k<s.d.length;k+=3){const e=Math.min(k+3,s.d.length-3);fill_(Math.min(s.d[k],s.d[e]),Math.min(s.d[k+1],s.d[e+1]),Math.max(s.d[k],s.d[e]),Math.max(s.d[k+1],s.d[e+1]))}}
  fill_(0,0,300,610);                                                     // the move and select buttons sit in this corner
  const up=new Array(nx).fill(0);let best=null;
  for(let b=0;b<ny;b++){
    for(let a=0;a<nx;a++)up[a]=full[b][a]?0:up[a]+1;
    for(let a=0;a<nx;a++){let h=ny;for(let z=a;z<nx&&up[z];z++){h=Math.min(h,up[z]);
      const rw=(z-a+1)*C-2*M,rh=h*C-2*M,w=Math.min(capW,rw,Math.min(capH,rh)*ratio);if(w<=0)continue;
      const x=(z+1)*C-M-w,y=(b+1-h)*C+M,v=Math.round(w/40)*1e6-y*10+x/10;if(!best||v>best.v)best={v,w,x,y}}}
  }
  if(!best)return null;const w=best.w,h=w/ratio;
  return Math.max(w,h)>=Math.min(1000,.6*Math.max(capW,capW/ratio))&&Math.min(w,h)>=Math.min(450,1000*Math.min(ratio,1/ratio),.6*Math.min(capW,capW/ratio))?[best.x,best.y,w,h]:null;
}
async function putPic(cv){
  const k=Math.min(1,1900/Math.max(cv.width,cv.height));
  if(k<1){const c=document.createElement('canvas');c.width=Math.round(cv.width*k);c.height=Math.round(cv.height*k);const x=c.getContext('2d');x.imageSmoothingQuality='high';x.drawImage(cv,0,0,c.width,c.height);cv=c}
  const blob=await new Promise(r=>cv.toBlob(r,'image/webp',.9)),u=rid()+rid(),a=cv.width/cv.height;
  try{await(await caches.open(IMGC)).put(ckey(u),new Response(blob,{headers:{'content-type':blob.type}}))}catch{}
  imgs.set(u,{pic:await decode(blob),ready:Promise.resolve()});upQ.push(upath(u));upSave();sendFiles();
  // beside or under what is on the page already; a new page only when no useful space is left
  let at_=findSpot(a),from=0;
  if(!at_){from=G.cur+1;if(!addPage())return false;at_=findSpot(a)}
  const s={i:rid(),p:pg(),t:2,c:0,w:0,o:++order,u,d:at_.map(Math.round)};
  addMany([s]);did({del:[s.i]});if(TOOLS[tool][1]>1&&TOOLS[tool][1]!==4)pick(lastInk);
  tip(from?`صفحة ${from} مليانة، فالصورة نزلت في صفحة ${G.cur+1}. ارجع بالأسهم اللي تحت.`:'الصورة نزلت على السبورة. حرّكها أو كبّرها من الزرار اللي في ركن السبورة.');
  return true;
}
async function pasteFile(f){
  if(!f||!/^image\//.test(f.type)){note('اختار صورة.');return}
  try{const m=await decode(f),c=document.createElement('canvas');c.width=m.width;c.height=m.height;const x=c.getContext('2d');x.fillStyle='#fff';x.fillRect(0,0,c.width,c.height);x.drawImage(m,0,0);await putPic(c)}catch{note('ما قدرتش أفتح الصورة دي. جرّب واحدة تانية.')}
}
$('pic').onclick=()=>$('picf').click();$('picf').onchange=e=>{pasteFile(e.target.files[0]);e.target.value=''};
addEventListener('paste',e=>{
  if(!B||/INPUT|TEXTAREA/.test(e.target.tagName))return;const f=[...(e.clipboardData?.files||[])].find(f=>/^image\//.test(f.type));
  if(clip&&(!f||!clip.away)){e.preventDefault();pastePic()}else if(f){e.preventDefault();pasteFile(f)}
});

/* ---------- shapes and icons ---------- */
// an object of type 3: d=[x,y,width,height], g=what it is (s-… shape, i-… icon), c=colour, w=line width,
// f=bits: 1 starts from the right, 2 starts from the bottom (lines only), 4 filled
const KP=.5523;
const ell=(p,x,y,w,h)=>p.ellipse(x+w/2,y+h/2,Math.abs(w/2),Math.abs(h/2),0,0,7);
const poly=(p,x,y,w,h,q)=>{q.forEach(([a,b],k)=>p[k?'lineTo':'moveTo'](x+a*w,y+b*h));p.closePath()};
const ngon=(n,r2)=>Array.from({length:r2?n*2:n},(_,k)=>{const a=-Math.PI/2+k*Math.PI*2/(r2?n*2:n),r=r2&&k%2?r2:1;return[Math.cos(a)*r,Math.sin(a)*r]});
const unit=q=>{const X=q.map(v=>v[0]),Y=q.map(v=>v[1]),a=Math.min(...X),b=Math.min(...Y),w=Math.max(...X)-a,h=Math.max(...Y)-b;return q.map(v=>[(v[0]-a)/w,(v[1]-b)/h])};
const LINES=new Set(['s-line','s-arrow','s-arrow2','s-numline']);
const SHAPES=[
  ['f-free','شكل حر: منحنيات وخطوط مستقيمة',(p,x,y,w,h)=>{p.moveTo(x,y+h*.95);p.lineTo(x+w*.12,y+h*.3);p.bezierCurveTo(x+w*.25,y-h*.15,x+w*.55,y,x+w*.6,y+h*.3);p.bezierCurveTo(x+w*.65,y+h*.5,x+w*.95,y+h*.3,x+w,y+h*.55);p.lineTo(x+w*.8,y+h*.95);p.closePath()}],
  ['s-arrow','سهم'],['s-arrow2','سهم بطرفين'],['s-line','خط مستقيم'],['s-numline','خط أعداد'],
  ['s-rect','مستطيل أو مربع',(p,x,y,w,h)=>p.rect(x,y,w,h)],
  ['s-round','مستطيل بأركان مدورة',(p,x,y,w,h)=>p.roundRect(x,y,w,h,Math.min(w,h)*.18)],
  ['s-oval','دايرة أو بيضاوي',ell],
  ['s-tri','مثلث',(p,...b)=>poly(p,...b,[[.5,0],[1,1],[0,1]])],
  ['s-rtri','مثلث قائم',(p,...b)=>poly(p,...b,[[0,0],[1,1],[0,1]])],
  ['s-diamond','معيّن',(p,...b)=>poly(p,...b,[[.5,0],[1,.5],[.5,1],[0,.5]])],
  ['s-para','متوازي أضلاع',(p,...b)=>poly(p,...b,[[.25,0],[1,0],[.75,1],[0,1]])],
  ['s-trap','شبه منحرف',(p,...b)=>poly(p,...b,[[.22,0],[.78,0],[1,1],[0,1]])],
  ['s-penta','خماسي',(p,...b)=>poly(p,...b,unit(ngon(5)))],
  ['s-hexa','سداسي',(p,...b)=>poly(p,...b,[[.25,0],[.75,0],[1,.5],[.75,1],[.25,1],[0,.5]])],
  ['s-star','نجمة',(p,...b)=>poly(p,...b,unit(ngon(5,.4)))],
  ['s-bubble','فقاعة كلام',(p,x,y,w,h)=>{const k=h*.78,r=Math.min(w,k)*.2;p.moveTo(x+r,y);p.arcTo(x+w,y,x+w,y+k,r);p.arcTo(x+w,y+k,x,y+k,r);p.lineTo(x+w*.42,y+k);p.lineTo(x+w*.2,y+h);p.lineTo(x+w*.22,y+k);p.arcTo(x,y+k,x,y,r);p.arcTo(x,y,x+w,y,r);p.closePath()}],
  ['s-cube','مكعب',(p,x,y,w,h)=>{const a=Math.min(w,h)*.28;poly(p,x,y,w,h,[[0,a/h],[a/w,0],[1,0],[1,1-a/h],[1-a/w,1],[0,1]]);p.moveTo(x,y+a);p.lineTo(x+w-a,y+a);p.lineTo(x+w-a,y+h);p.moveTo(x+w-a,y+a);p.lineTo(x+w,y)},
    (p,x,y,w,h)=>{const a=Math.min(w,h)*.28;for(const [m,n] of[[x+a,y],[x+w,y+h-a],[x,y+h]]){p.moveTo(x+a,y+h-a);p.lineTo(m,n)}}],
  ['s-cyl','أسطوانة',(p,x,y,w,h)=>{const r=Math.min(h*.14,w*.3);p.moveTo(x,y+r);p.lineTo(x,y+h-r);p.ellipse(x+w/2,y+h-r,w/2,r,0,Math.PI,0,true);p.lineTo(x+w,y+r);p.ellipse(x+w/2,y+r,w/2,r,0,0,Math.PI,true);p.ellipse(x+w/2,y+r,w/2,r,0,Math.PI,0,true)},
    (p,x,y,w,h)=>{const r=Math.min(h*.14,w*.3);p.moveTo(x,y+h-r);p.ellipse(x+w/2,y+h-r,w/2,r,0,Math.PI,2*Math.PI)}],
  ['s-cone','مخروط',(p,x,y,w,h)=>{const r=Math.min(h*.14,w*.3);p.moveTo(x+w/2,y);p.lineTo(x,y+h-r);p.ellipse(x+w/2,y+h-r,w/2,r,0,Math.PI,0,true);p.closePath()},
    (p,x,y,w,h)=>{const r=Math.min(h*.14,w*.3);p.moveTo(x,y+h-r);p.ellipse(x+w/2,y+h-r,w/2,r,0,Math.PI,2*Math.PI)}],
  ['s-pyr','هرم',(p,x,y,w,h)=>{poly(p,x,y,w,h,[[.5,0],[0,.8],[.62,1],[1,.74]]);p.moveTo(x+w*.5,y);p.lineTo(x+w*.62,y+h)},
    (p,x,y,w,h)=>{const e=[x+w*.38,y+h*.54];for(const [a,b] of[[.5,0],[0,.8],[1,.74]]){p.moveTo(...e);p.lineTo(x+w*a,y+h*b)}}],
  ['s-ball','كرة',(p,x,y,w,h)=>{ell(p,x,y,w,h);p.moveTo(x+w,y+h/2);p.ellipse(x+w/2,y+h/2,w/2,h*.15,0,0,Math.PI)},
    (p,x,y,w,h)=>{p.moveTo(x,y+h/2);p.ellipse(x+w/2,y+h/2,w/2,h*.15,0,Math.PI,2*Math.PI)}],
  ['s-table','جدول',(p,x,y,w,h)=>{p.rect(x,y,w,h);for(const k of[1,2]){p.moveTo(x+w*k/3,y);p.lineTo(x+w*k/3,y+h);p.moveTo(x,y+h*k/3);p.lineTo(x+w,y+h*k/3)}}],
  ['s-axes','محاور س وص',(p,x,y,w,h)=>{const a=Math.min(w,h)*.06,m=x+w/2,n=y+h/2;p.moveTo(x,n);p.lineTo(x+w,n);p.moveTo(m,y+h);p.lineTo(m,y);p.moveTo(x+w-a,n-a);p.lineTo(x+w,n);p.lineTo(x+w-a,n+a);p.moveTo(m-a,y+a);p.lineTo(m,y);p.lineTo(m+a,y+a)}],
  ['s-brace','قوس تجميع',(p,x,y,w,h)=>{const r=Math.min(w/2,h/4),m=x+w/2;p.moveTo(x+w,y);p.quadraticCurveTo(m,y,m,y+r);p.lineTo(m,y+h/2-r);p.quadraticCurveTo(m,y+h/2,x,y+h/2);p.quadraticCurveTo(m,y+h/2,m,y+h/2+r);p.lineTo(m,y+h-r);p.quadraticCurveTo(m,y+h,x+w,y+h)}]];
const NOFILL=new Set([...LINES,'s-axes','s-brace']);
const SH=new Map(SHAPES.map(q=>[q[0],q[2]])),HID=new Map(SHAPES.filter(q=>q[3]).map(q=>[q[0],q[3]])),IC=new Map(ICONS.map(q=>['i-'+q[0],q[2]])),ICP=new Map();
const isMk=s=>/^k-[1-5lv]$/.test(s?.g||''),isWord=s=>s?.g==='k-l'||s?.g==='k-v',hasVal=s=>/^a-[1-4]$/.test(s?.g||'')||isWord(s);
const isObj=s=>s.t>1, isLine=s=>s?.t===3&&LINES.has(s.g), keepsRatio=s=>s.t===2||s.t===4||/^[akc]-/.test(s.g||'')||s.g?.startsWith('i-');
const okKind=g=>SH.has(g)||IC.has(g)||/^(a-[1-4]|k-[1-5lv]|c-1)$/.test(g)||g==='f-fill'||g==='f-brush';
const ends=(d,f)=>{const a=[f&1?d[0]+d[2]:d[0],f&2?d[1]+d[3]:d[1]];return[a,[2*d[0]+d[2]-a[0],2*d[1]+d[3]-a[1]]]};
const boxOf=(a,b)=>({d:[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.abs(a[0]-b[0]),Math.abs(a[1]-b[1])],f:(a[0]>b[0]?1:0)|(a[1]>b[1]?2:0)});
const RAD=Math.PI/180;
const turn=(x,y,a)=>{const c=Math.cos(a*RAD),n=Math.sin(a*RAD);return[x*c-y*n,x*n+y*c]};
const mid=d=>[d[0]+d[2]/2,d[1]+d[3]/2];
const toWorld=(d,a,x,y)=>{const m=mid(d),q=turn(x-m[0],y-m[1],a||0);return[m[0]+q[0],m[1]+q[1]]};      // a point of the unturned box, as seen on the page
const toBox=(d,a,x,y)=>toWorld(d,-(a||0),x,y);
const spread=(d,a)=>{if(!a)return d;const c=Math.abs(Math.cos(a*RAD)),n=Math.abs(Math.sin(a*RAD)),w=d[2]*c+d[3]*n,h=d[2]*n+d[3]*c,m=mid(d);return[m[0]-w/2,m[1]-h/2,w,h]};   // the upright box around it
const inside=(d,a)=>{const b=spread(d,a),x=b[2]>W?(W-b[2])/2:clamp(b[0],0,W-b[2]),y=b[3]>H?(H-b[3])/2:clamp(b[1],0,H-b[3]);return[d[0]+x-b[0],d[1]+y-b[1],d[2],d[3]]};
function drawObj(c,s){
  if(s.r){const m=mid(s.d);c.save();c.translate(...m);c.rotate(s.r*RAD);c.translate(-m[0],-m[1]);drawObj(c,{...s,r:0,up:s.r});c.restore();return}
  if(s.t===2){drawPic(c,s);return}
  if(s.t===3&&s.f&1&&!isLine(s)){c.save();c.translate(2*s.d[0]+s.d[2],0);c.scale(-1,1);drawObj(c,{...s,f:s.f&~1});c.restore();return}      // a mirrored shape
  if(s.t===4){c.save();drawText(c,s);c.restore();return}
  const [x,y,w,h]=s.d,col=COL[s.c]||COL[0],lw=[12,20,34][s.w]||20;
  c.save();c.strokeStyle=c.fillStyle=col;c.lineWidth=lw;c.lineCap=c.lineJoin='round';
  if(isLine(s)){
    const [a,b]=ends(s.d,s.f),an=Math.atan2(b[1]-a[1],b[0]-a[0]),L=Math.hypot(b[0]-a[0],b[1]-a[1]),hd=s.g==='s-numline'?Math.min(L*.07+24,120):Math.min(L*.4,70+lw*3.4);
    c.translate(...a);c.rotate(an);c.beginPath();c.moveTo(0,0);c.lineTo(L,0);
    const tip_=(q,z)=>{c.moveTo(q-z*hd,-hd*.6);c.lineTo(q,0);c.lineTo(q-z*hd,hd*.6)};
    if(s.g!=='s-line')tip_(L,1);if(s.g==='s-arrow2'||s.g==='s-numline')tip_(0,-1);
    if(s.g==='s-numline'){const n=10,g=(L-hd*3)/n;if(g>18)for(let k=0;k<=n;k++){const q=hd*1.5+k*g;c.moveTo(q,-hd*.45);c.lineTo(q,hd*.45)}}
    c.stroke();c.restore();return;
  }
  if(s.g.startsWith('i-')){
    let p=ICP.get(s.g);if(!p&&IC.has(s.g))ICP.set(s.g,p=new Path2D(IC.get(s.g)));
    if(p){c.translate(x,y);c.scale(w/24,h/24);c.lineWidth=[1.4,2,2.8][s.w]||2;if(s.f&4){c.globalAlpha=.28;c.fill(p);c.globalAlpha=1}c.stroke(p)}
    c.restore();return;
  }
  if(/^[akc]-/.test(s.g)){c.restore();(s.g==='c-1'?drawComp:isMk(s)?drawMk:drawAng)(c,s);return}
  if(s.g==='f-brush'){c.restore();drawBrush(c,s);return}
  if(s.g==='f-fill'){if(s.q){c.fillStyle=fillCol(s);c.beginPath();trace(c,s);c.fill('evenodd')}c.restore();return}
  const fn=s.q?p=>trace(p,s):SH.get(s.g);if(fn){c.beginPath();fn(c,x,y,Math.max(w,1),Math.max(h,1));if(s.f&4&&!NOFILL.has(s.g)){c.globalAlpha=.25;c.fill();c.globalAlpha=1}c.stroke();
    const hid_=HID.get(s.g);if(hid_){c.beginPath();hid_(c,x,y,Math.max(w,1),Math.max(h,1));c.setLineDash([lw*2.2,lw*2.2]);c.lineWidth=lw*.75;c.stroke()}}
  c.restore();
}

/* choosing, moving and sizing: the same for pictures, shapes and icons */
const COR=[[0,0],[1,0],[0,1],[1,1]],MOVE=8,SHAPE=9,TEXT=10,LASSO=11,POT=12;
let textAt=null;
let angTap=null,making=null,adjusting=false,kindNow='s-arrow',fillNow=false,autoMove=false;
// the handles: two ends of a line; otherwise four corners, then the turning handle
const spinAt=(d,a)=>{const up=toWorld(d,a,d[0]+d[2]/2,d[1]-210);return up[0]>60&&up[0]<W-60&&up[1]>60&&up[1]<H-60?[up,0]:[toWorld(d,a,d[0]+d[2]/2,d[1]+d[3]+210),1]};
const grips=(s,d=s.d,f=s.f,a=s.r)=>isLine(s)?ends(d,f):[...COR.map(([p,q])=>toWorld(d,a,d[0]+p*d[2],d[1]+q*d[3])),spinAt(d,a)[0]];
function picAt(x,y){
  const T=70,all=onPage().filter(isObj).reverse().filter(s=>{
    if(isLine(s)){const [a,b]=ends(s.d,s.f),vx=b[0]-a[0],vy=b[1]-a[1],u=clamp(((x-a[0])*vx+(y-a[1])*vy)/(vx*vx+vy*vy||1),0,1);return Math.hypot(x-a[0]-u*vx,y-a[1]-u*vy)<T+20}
    if(isFill(s))return holds(s,x,y);
    if(s.g==='c-1'){const v=Math.hypot(x-mid(s.d)[0],y-mid(s.d)[1]),R=s.d[2]/2;return Math.abs(v-R)<90||v<70||(s.f&4&&v<R)}
    if(isMk(s))return onLabel(s,x,y)||Math.hypot(x-mid(s.d)[0],y-mid(s.d)[1])<(isWord(s)?60:110);
    const [p,q]=toBox(s.d,s.r,x,y);return p>=s.d[0]-T&&p<=s.d[0]+s.d[2]+T&&q>=s.d[1]-T&&q<=s.d[1]+s.d[3]+T});
  // an empty frame gives way to what is inside it, unless its edge was pressed
  const solid=s=>s.t===2||s.t===4||isLine(s)||isFill(s)||s.g.startsWith('i-')||/^[akc]-/.test(s.g)||s.f&4||(([p,q])=>Math.min(Math.abs(p-s.d[0]),Math.abs(p-s.d[0]-s.d[2]),Math.abs(q-s.d[1]),Math.abs(q-s.d[1]-s.d[3]))<T*1.5)(toBox(s.d,s.r,x,y));
  return all.find(s=>onLabel(s,x,y))||all.find(solid)||all[0];
}
const gripAt=(x,y)=>{const cur=S.get(sel);if(!cur||cur.p!==pg())return -1;// while drawing shapes only the handle itself counts, so the next shape can start right beside this one
  const R=tool>=SHAPE?(kind_==='touch'?Math.max(64,15/box.width*W):60):Math.max(110,26/box.width*W);let k=-1,m=R;grips(cur).forEach((q,n)=>{const v=Math.hypot(x-q[0],y-q[1]);if(v<m){m=v;k=n}});return k};
function bar(){
  const s=S.get(sel),l=grp?members():s?[s]:[],draw=tool===SHAPE||tool===TEXT,col=l.filter(q=>q.t!==2&&q.t!==1&&!isFill(q)),same=new Set(col.map(q=>q.c));
  $('pbar').hidden=!l.length;$('pbar').classList.toggle('side',draw);$('copp').hidden=$('cutp').hidden=$('xfb').hidden=draw;$('ped').hidden=s?.t!==4&&!hasVal(s);$('ped').textContent=isAng(s)||s?.g==='k-l'?'عدّل القيمة':'عدّل';
  $('pfill').textContent=draw?'تلوين':'تلوين من جوه';$('pfill').hidden=s?.t!==3||NOFILL.has(s.g)||isFill(s)||isMk(s)||(s.g==='c-1'&&s.s<360);$('pfill').setAttribute('aria-pressed',!!(s?.f&4));
  $('pcol').hidden=!col.length;[...$('pcol').children].forEach((b,k)=>b.setAttribute('aria-pressed',same.size===1&&same.has(k)));
}
function choose(i){sel=i;grp=null;bar();redrawTop()}
function grabPic(e){
  const [x,y]=at(e),k=gripAt(x,y),cur=S.get(sel);
  if(k>=0){drag={s:cur,x,y,k,d:[...cur.d],f:cur.f,r:cur.r||0,flip:k===4&&spinAt(cur.d,cur.r)[1]};redraw();return}
  if(grp&&startGroup(e))return;
  const s=picAt(x,y),was=!!s&&s.i===sel;
  if(s&&!was&&tool===MOVE){const own=isAng(s)||isMk(s)?hostOf(s):null,l=withMarks(family(own||s));if(l.length>1){missed=0;autoMove=false;chooseMany(l.map(q=>q.i));gmove={l,b:around(l),k:-1,p:[x,y],z:1,x:0,y:0,a:0,again:!!own,ids:new Set(grp)};redraw();return}}      // a coloured shape moves with its colours
  choose(s?.i||null);if(s){missed=0;drag={was,s,x,y,k:-1,d:[...s.d],f:s.f,r:s.r||0};redraw()}
  else if(!onPage().some(isObj))tip('مفيش صور أو أشكال في الصفحة دي. لو عايز تكتب، اختار لون من تحت.');
  else if(++missed>1){missed=0;tip('أداة التحريك هي المختارة. اختار لون من تحت عشان تكتب.')}
}
const straight=(a,b)=>{const dx=Math.abs(b[0]-a[0]),dy=Math.abs(b[1]-a[1]);return dy<dx*.06?[b[0],a[1]]:dx<dy*.06?[a[0],b[1]]:b};
function movePic(e){
  if(!drag)return;const [x,y]=at(e),s=drag.s,[a,b,w,h]=s.d;
  if(drag.k<0){drag.d=inside([a+x-drag.x,b+y-drag.y,w,h],s.r);return}
  if(isLine(s)){const p=ends(s.d,s.f),o=p[1-drag.k],n=snapTo([x,y],s.i)||straight(o,[x,y]),q=drag.k?boxOf(o,n):boxOf(n,o);drag.d=q.d;drag.f=q.f|(s.f&4);return}
  if(drag.k===4){                                                                        // turning, with a light catch every 15 degrees
    const m=mid(s.d);let v=Math.atan2(y-m[1],x-m[0])/RAD+90+(drag.flip?180:0);v=((v%360)+360)%360;const n=Math.round(v/15)*15;if(Math.abs(v-n)<(n%45?2.5:5))v=n;drag.r=Math.round(v)%360;return}
  // sizing is worked out in the object's own direction; the opposite corner stays where it is on the page
  const [cx,cy]=COR[drag.k],fix=toWorld(s.d,s.r,cx?a:a+w,cy?b:b+h),v=turn(x-fix[0],y-fix[1],-(s.r||0)),sx=cx?1:-1,sy=cy?1:-1;let nw,nh,ux=sx,uy=sy;
  if(keepsRatio(s)){const r=w/h,least=s.t===2?260:s.t===4?90:140;nw=Math.max(v[0]*sx,v[1]*sy*r,least);if(!s.r)nw=Math.min(nw,cx?W-fix[0]:fix[0],(cy?H-fix[1]:fix[1])*r);else nw=Math.min(nw,W);nh=nw/r}
  else{ux=Math.sign(v[0])||sx;uy=Math.sign(v[1])||sy;nw=Math.max(60,Math.abs(v[0]));nh=Math.max(60,Math.abs(v[1]))}
  const c=turn(ux*nw/2,uy*nh/2,s.r||0);drag.d=[fix[0]+c[0]-nw/2,fix[1]+c[1]-nh/2,nw,nh];
}
const change=(s,p)=>{const op=run({swap:{i:s.i,s:{...s,...p}}});did(op);choose(op.swap.i)};
function dropPic(){
  const g=drag;drag=null;if(!g)return;const d=g.d.map(Math.round);
  if(S.has(g.s.i)&&(g.r!==(g.s.r||0)||g.f!==g.s.f||d.some((v,k)=>Math.abs(v-g.s.d[k])>3)))change(g.s,{d,...(g.s.t===3?{f:g.f}:{}),r:g.r});
  else if(g.k<0&&(g.s.t===4||hasVal(g.s))&&(g.was||tool===TEXT)&&S.has(g.s.i))editIt(g.s);          // a press on words already chosen opens them
  redraw();redrawTop();
}
function drawSel(c){
  drawGuide(c);drawCut(c);drawArea(c);drawBox(c);drawFree(c);
  if(making)drawObj(c,making);
  if(drag&&drag.s.p===pg())drawObj(c,{...drag.s,d:drag.d,f:drag.f,r:drag.r});
  const s=drag?.s||S.get(sel);if(!s||TOOLS[tool][1]<4||s.p!==pg())return;const d=drag?.d||s.d,f=drag?drag.f:s.f,a=drag?drag.r:s.r||0,g=grips(s,d,f,a);
  c.save();c.strokeStyle='#ff5a3c';c.fillStyle='#fff';c.lineWidth=s.t===2?12:7;
  if(!isLine(s)){const down=drag?.k===4?drag.flip:spinAt(d,a)[1];if(drag?.k===4)g[4]=toWorld(d,a,d[0]+d[2]/2,down?d[1]+d[3]+210:d[1]-210);
    c.beginPath();[0,1,3,2].forEach((k,n)=>c[n?'lineTo':'moveTo'](...g[k]));c.closePath();c.moveTo(...toWorld(d,a,d[0]+d[2]/2,down?d[1]+d[3]:d[1]));c.lineTo(...g[4]);c.stroke()}
  c.lineWidth=12;g.forEach((q,k)=>{c.beginPath();c.arc(q[0],q[1],k===4?58:42,0,7);c.fillStyle=k===4?'#ff5a3c':'#fff';c.fill();c.stroke()});
  if(g[4]){const [x,y]=g[4];c.strokeStyle='#fff';c.lineWidth=10;c.beginPath();c.arc(x,y,28,-.6,4.2);c.stroke();const e=[x+28*Math.cos(-.6),y+28*Math.sin(-.6)];c.beginPath();c.moveTo(e[0]-20,e[1]-4);c.lineTo(e[0]+3,e[1]+1);c.lineTo(e[0]+6,e[1]-22);c.stroke();
    if(drag?.k===4){c.font='700 92px Alexandria,Tahoma,sans-serif';c.textAlign='center';c.textBaseline='middle';c.direction='ltr';const tx=clamp(x+(x>W-420?-230:230),150,W-150);c.lineWidth=26;c.strokeText(Math.round(a)+'°',tx,y);c.fillStyle='#b3260c';c.fillText(Math.round(a)+'°',tx,y)}}
  c.restore();
}
// after something is added it is selected, and the next press on an empty place goes back to writing
const adopt=s=>{addMany([s]);did({del:[s.i]});if(!(tool===SHAPE&&(s.g===kindNow||(kindNow==='c-2'&&s.g==='c-1')))&&!(tool===TEXT&&s.t===4)){pick(MOVE);autoMove=true}choose(s.i)};   // drawing shapes goes on; anything else is ready to be placed
let shCol=0;
const inkCol=()=>TOOLS[lastInk][1]===0?TOOLS[lastInk][2]:0;
const newObj=(g,d,f=0)=>({i:rid(),p:pg(),t:3,c:tool===SHAPE?shCol:inkCol(),w:wid,o:++order,g,f:f|(fillNow&&!NOFILL.has(g)?4:0),d:d.map(Math.round)});
function startShape(e){if(kindNow==='f-free'){freeDown(e);return}if(/^[ak]-/.test(kindNow)){making=null;angTap=at(e);return}if(kindNow[0]==='c'&&kindNow[1]==='-'){compDown(e);return}const q=at(e),a=snapTo(q)||q;making={...newObj(kindNow,[a[0],a[1],0,0]),from:a}}
function growShape(e){
  if(free){(e.getCoalescedEvents?.().length?e.getCoalescedEvents():[e]).forEach(freeMove);return}
  if(kindNow==='c-1'||kindNow==='c-2'){compMove(e);return}
  if(!making)return;const a=making.from;let b=at(e);
  if(isLine(making))b=snapTo(b)||straight(a,b);
  else{const w=Math.abs(b[0]-a[0]),h=Math.abs(b[1]-a[1]);if(e.shiftKey||(w&&h&&w/h>.88&&w/h<1.14)){const m=Math.min(Math.max(w,h),b[0]<a[0]?a[0]:W-a[0],b[1]<a[1]?a[1]:H-a[1]);b=[a[0]+Math.sign(b[0]-a[0])*m,a[1]+Math.sign(b[1]-a[1])*m]}}
  const q=boxOf(a,b);making.d=q.d.map(Math.round);making.f=(making.f&4)|(isLine(making)?q.f:0);
}
function endShape(){
  if(free){freeUp();return}
  if(angTap){const p=angTap;angTap=null;(kindNow[0]==='k'?placeMk:placeAng)(p);return}
  if(kindNow==='c-1'||kindNow==='c-2'){compUp();return}
  const {from,...s}=making||{};making=null;if(!s.g)return;
  if(Math.max(s.d[2],s.d[3])<90){const w=isLine(s)?1000:800,h=isLine(s)?0:s.g==='s-brace'?1000:['s-rect','s-round','s-table','s-para','s-trap','s-bubble'].includes(s.g)?560:800,q=s.g==='s-brace'?300:w;   // only a tap: a usual size around it
    s.d=[clamp(from[0]-q/2,40,W-q-40),clamp(from[1]-h/2,40,H-h-40),q,h].map(Math.round);s.f&=4}
  adopt(s);
}
for(const id of['pbar','mv','mq','fb','potc','bb'])for(const t of['pointerdown','pointermove','pointerup'])$(id).addEventListener(t,e=>e.stopPropagation());   // the board under them must not take the press
$('mv').onclick=()=>{if(tool===MOVE)pick(lastInk);else{pick(MOVE);autoMove=false;choose(sel)}};
$('pcol').innerHTML=COL.slice(0,5).map((c,k)=>`<button data-k="${k}" aria-label="${TOOLS[k][0]}" title="${TOOLS[k][0]}"><i style="background:${c}"></i></button>`).join('');
$('pcol').onclick=e=>{
  const b=e.target.closest('button'),s=S.get(sel);if(!b)return;const k=+b.dataset.k;if(tool===SHAPE||tool===TEXT)shCol=k;
  if(grp){const l=members().filter(q=>q.t!==2&&q.t!==1&&!isFill(q)&&q.c!==k),all=[...grp];if(l.length){const op=run({gswap:{ids:l.map(q=>q.i),items:l.map(q=>({...q,c:k}))}});did(op);chooseMany(all.map(now_))}}
  else if(s&&!isFill(s)&&s.c!==k)change(s,{c:k});
};
$('pfill').onclick=()=>{const s=S.get(sel);if(!s)return;if(tool===SHAPE)setFill(!(s.f&4));change(s,{f:s.f^4})};
/* the two lists */
const thumb=g=>{const c=document.createElement('canvas');c.width=c.height=88;const x=c.getContext('2d');x.scale(.088,.088);const ln=LINES.has(g),w=g==='s-brace'?300:740,h=ln?(g==='s-numline'?0:560):['s-rect','s-round','s-table','s-para','s-trap'].includes(g)?520:740;
  drawObj(x,{t:3,g,c:0,w:g==='s-numline'?1:2,f:ln&&h?2:0,d:[500-w/2,500-h/2,w,h]});return c};
for(const [g,n] of SHAPES){const b=btn('','',()=>{kindNow=g;if(tool!==SHAPE)shCol=inkCol();pops();pick(SHAPE);tip(g==='f-free'?'دوسة بتعمل خط مستقيم، وسحبة بتعمل منحنى. ارجع للنقطة البرتقالي عشان تقفله.':'اسحب على السبورة عشان ترسم. وكرّر الشكل براحتك لحد ما تختار قلم.')});b.title=n;b.setAttribute('aria-label',n);b.dataset.g=g;b.append(thumb(g));$('shl').append(b)}
const setFill=v=>{fillNow=v;$('shf').setAttribute('aria-pressed',v);$('shf').textContent=v?'ملوّن من جوه':'فاضي من جوه'};
$('shf').onclick=()=>setFill(!fillNow);
const plain=t=>t.toLowerCase().replace(/[أإآ]/g,'ا').replace(/ة/g,'ه').replace(/ى/g,'ي').replace(/[\u064b-\u0652]/g,'');
for(const [n,ar,d] of ICONS){const b=btn('','',()=>{pops();const q=findSpot(1,560,560)||[W/2-280,H/2-280,560,560];adopt(newObj('i-'+n,q));tip('الأيقونة نزلت. اسحبها للمكان اللي عايزه، وكبّرها من الأركان.')});
  b.title=ar;b.setAttribute('aria-label',ar);b.dataset.q=plain(ar+' '+n);b.innerHTML=`<svg viewBox="0 0 24 24"><path d="${d}"/></svg>`;$('icl').append(b)}
$('icq').oninput=()=>{const q=plain($('icq').value.trim());let n=0;for(const b of $('icl').children){b.hidden=!!q&&!q.split(/\s+/).every(v=>b.dataset.q.includes(v));if(!b.hidden)n++}$('ic0').hidden=n>0};
const pops=id=>{for(const k of['shp','icn','rbm'])$(k).hidden=k!==id;$('shb').setAttribute('aria-expanded',id==='shp');$('icb').setAttribute('aria-expanded',id==='icn');if(id){menu(false);smenu(false)}};
$('shb').onclick=()=>pops($('shp').hidden?'shp':'');
$('icb').onclick=()=>{pops($('icn').hidden?'icn':'');if(!$('icn').hidden&&role==='lap')$('icq').focus()};

/* ---------- a free closed shape: a tap adds a straight side, a drag adds a curve ---------- */
// t=3 with g 'f-free' (an outline) or 'f-fill' (a coloured area); q = closed outlines, each [x,y,x,y,…] in ten-thousandths of the box d
// free = {p,segs:[[x,y]…][],cur:[[x,y]…]|null}
const freePts=()=>free?free.segs.flat():[];
const reach=()=>Math.max(80,22/box.width*W);
// keeps the bends and drops the points that add nothing
function thin(p,eps){
  if(p.length<3)return p;const keep_=new Uint8Array(p.length),st=[[0,p.length-1]];keep_[0]=keep_[p.length-1]=1;
  while(st.length){const [a,b]=st.pop(),[x,y]=p[a],vx=p[b][0]-x,vy=p[b][1]-y,q=vx*vx+vy*vy;let m=eps,n=-1;
    for(let k=a+1;k<b;k++){const u=q?clamp(((p[k][0]-x)*vx+(p[k][1]-y)*vy)/q,0,1):0,v=Math.hypot(p[k][0]-x-u*vx,p[k][1]-y-u*vy);if(v>m){m=v;n=k}}
    if(n>0){keep_[n]=1;st.push([a,n],[n,b])}}
  return p.filter((_,k)=>keep_[k]);
}
function smooth(p){
  const r=[p[0]];let left=26;
  for(let k=1;k<p.length;k++){let [x,y]=p[k-1];const L=Math.hypot(p[k][0]-x,p[k][1]-y);let u=0;while(L-u>=left){u+=left;left=26;r.push([x+(p[k][0]-x)*u/L,y+(p[k][1]-y)*u/L])}left-=L-u}
  r.push(p[p.length-1]);
  for(let n=0;n<7;n++)for(let k=1,a=r[0];k<r.length-1;k++){const b=r[k];r[k]=[(a[0]+2*b[0]+r[k+1][0])/4,(a[1]+2*b[1]+r[k+1][1])/4];a=b}
  return r;
}
const along=p=>{let l=0;for(let k=1;k<p.length;k++)l+=Math.hypot(p[k][0]-p[k-1][0],p[k][1]-p[k-1][1]);return l};
function freeBar(){$('fb').hidden=!free||free.p!==pg();if(free)$('fb1').disabled=freePts().length<3;$('undo').disabled=!undoS.length&&!free}
function freeDown(e){
  if(free&&free.p!==pg())freeEnd(false);
  if(!free){choose(null);free={p:pg(),segs:[],cur:null}}
  const q=at(e),z=snapTo(q);free.sn=!!z;free.cur=[z||q.slice(0,2)];freeBar();
}
function freeMove(e){if(!free?.cur)return;const p=at(e),q=free.cur[free.cur.length-1];if(Math.hypot(p[0]-q[0],p[1]-q[1])>4)free.cur.push([p[0],p[1]])}
function freeUp(){
  const c=free?.cur;if(!c)return;free.cur=null;const z=c.length>1?snapTo(c[c.length-1]):null;if(z)c[c.length-1]=z;const R=reach(),all=freePts(),first=all[0],last=all[all.length-1],a=c[0],b=c[c.length-1],gap=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
  const tap=Math.max(...c.map(p=>gap(p,a)))<Math.max(50,14/box.width*W);
  if(tap){
    if(!first)free.segs.push([a]);
    else if(gap(a,first)<R&&all.length>2)return freeEnd(true);
    else if(gap(a,last)>30)free.segs.push([free.sn?a:straight(last,a)]);
  }else{
    let p=c;if(last&&gap(a,last)<R)p=[last,...c.filter((_,k)=>k>2||gap(c[k],last)>30)];
    const s=p[0],L=gap(s,b),vx=b[0]-s[0],vy=b[1]-s[1],off=L?Math.max(...p.map(q=>Math.abs((q[0]-s[0])*vy-(q[1]-s[1])*vx)/L)):1e9,flat_=L>along(p)*.93&&off<L*.035,f=first||s,shut=gap(b,f)<R&&(all.length>2||along(p)>R*4);
    p=flat_?[s,shut?f:z?b:straight(s,b)]:smooth(p);if(shut&&!flat_)p[p.length-1]=f;if(last===s)p=p.slice(1);if(shut)p=p.slice(0,-1);
    if(shut&&!last&&!flat_)for(let n=0;n<8;n++)for(let k=-5;k<6;k++){const N=p.length,u=p[(k-1+N)%N],v=p[(k+N)%N],w=p[(k+1)%N<0?(k+1+N)%N:(k+1)%N];p[(k+N)%N]=[(u[0]+2*v[0]+w[0])/4,(u[1]+2*v[1]+w[1])/4]}      // one loop: no corner where it closes

    free.segs.push(p);if(shut&&freePts().length>2)return freeEnd(true);
  }
  freeBar();redraw();
}
function freeBack(){if(!free)return;free.segs.pop();free.cur=null;if(!free.segs.length)free=null;freeBar();ui();redrawTop()}
const packed=(list,d)=>list.map(p=>p.flatMap(([x,y])=>[Math.round((x-d[0])/d[2]*1e4),Math.round((y-d[1])/d[3]*1e4)]));
const extent=p=>{let x=1e9,y=1e9,r=-1e9,b=-1e9;for(const [a,c] of p){if(a<x)x=a;if(a>r)r=a;if(c<y)y=c;if(c>b)b=c}x=Math.floor(x);y=Math.floor(y);return[x,y,Math.max(1,Math.ceil(r)-x),Math.max(1,Math.ceil(b)-y)]};
function freeEnd(stay){                             // stay: the shape is selected and drawing goes on; otherwise it is only kept
  const f=free;if(!f)return;let p=f.segs.flat();free=null;freeBar();
  if(p.length>2){for(let k=1.2;k<9;k++){const q=thin([...p,p[0]],k).slice(0,-1);if(q.length<600){p=q;break}}}
  const d=p.length>2?extent(p):null;
  if(d&&p.length<600&&Math.min(d[2],d[3])>=30){const s={...newObj('f-free',d),p:f.p,c:shCol,q:packed([p],d)};if(stay)adopt(s);else{addMany([s]);did({del:[s.i]})}}
  else if(stay)tip('الشكل لسه مش مقفول. ضيف نقطة كمان.');
  redraw();redrawTop();
}
function drawFree(c){
  if(!free||free.p!==pg())return;const p=[...freePts(),...(free.cur||[])];if(!p.length)return;const f=p[0];
  c.save();c.lineCap=c.lineJoin='round';c.strokeStyle=COL[shCol];c.lineWidth=[12,20,34][wid];c.beginPath();p.forEach((q,k)=>c[k?'lineTo':'moveTo'](...q));c.stroke();
  c.lineWidth=12;c.strokeStyle='#ff5a3c';c.fillStyle='#fff';const l=p[p.length-1];if(l!==f){c.beginPath();c.arc(...l,30,0,7);c.fill();c.stroke()}c.fillStyle='#ff5a3c';c.beginPath();c.arc(...f,52,0,7);c.fill();c.strokeStyle='#fff';c.stroke();c.restore();
}
$('fb1').onclick=()=>freeEnd(true);$('fb2').onclick=freeBack;$('fb3').onclick=()=>{free=null;freeBar();ui();redrawTop()};
addEventListener('keydown',e=>{if(!free||/INPUT|TEXTAREA/.test(e.target.tagName))return;if(e.key==='Enter'){e.preventDefault();freeEnd(true)}else if(e.key==='Backspace'){e.preventDefault();e.stopImmediatePropagation();freeBack()}else if(e.key==='Escape')$('fb3').click()},true);

/* ---------- the paint pot: colours the closed area that was pressed, whatever closes it ---------- */
const FC=['#e23b2e','#ffd9d3','#ff8f1f','#ffe3c2','#ffd21f','#fff4b8','#3fae4a','#d3f0d0','#14b3c4','#cdf1f4','#2f74e6','#d3e3ff','#9441c6','#ecd9f8','#8a6142','#dfe3e4'];
const FN=['أحمر','أحمر فاتح','برتقالي','برتقالي فاتح','أصفر','أصفر فاتح','أخضر','أخضر فاتح','تركواز','تركواز فاتح','أزرق','أزرق فاتح','بنفسجي','بنفسجي فاتح','بني','رمادي فاتح'];
const trace=(p,s,[x,y,w,h]=s.d)=>{for(const a of s.q){for(let k=0;k<a.length;k+=2)p[k?'lineTo':'moveTo'](x+a[k]/1e4*w,y+a[k+1]/1e4*h);p.closePath()}};
let potCol=4,potAt=null;                            // 16 = take the colour away
// the page is looked at in cells of 3 units
const GC=3,GW=Math.ceil(W/GC),GH=Math.ceil(H/GC);let pot_=null;
function potCtx(){if(!pot_){const c=document.createElement('canvas');c.width=GW;c.height=GH;pot_=c.getContext('2d',{willReadFrequently:true})}pot_.setTransform(1,0,0,1,0,0);pot_.clearRect(0,0,GW,GH);pot_.setTransform(1/GC,0,0,1/GC,0,0);return pot_}
function solidOf(f,b){                              // b: the only part of the page that matters
  const c=potCtx(),m=new Uint8Array(GW*GH);f(c);const x=b?clamp(Math.floor(b[0]/GC)-2,0,GW-1):0,y=b?clamp(Math.floor(b[1]/GC)-2,0,GH-1):0,w=b?Math.min(GW-x,Math.ceil(b[2]/GC)+5):GW,h=b?Math.min(GH-y,Math.ceil(b[3]/GC)+5):GH,a=c.getImageData(x,y,w,h).data;
  for(let v=0,k=3;v<h;v++)for(let u=0;u<w;u++,k+=4)if(a[k]>80)m[(y+v)*GW+x+u]=1;return m}
function flood(open,k0){                            // null when it runs to the edge of the page: the area is not closed
  const m=new Uint8Array(GW*GH),st=new Int32Array(GW*GH);let n=1;st[0]=k0;m[k0]=1;
  while(n){const k=st[--n],x=k%GW;if(x===0||x===GW-1||k<GW||k>=GW*(GH-1))return null;
    for(const j of[k-1,k+1,k-GW,k+GW])if(!m[j]&&open(j)){m[j]=1;st[n++]=j}}
  return m;
}
function areaAt(x,y){
  const wall=solidOf(c=>{for(const s of onPage())if(!s.t)ink(c,{...s,c:0});else if(s.t===3&&!isFill(s)&&!/^[ak]-/.test(s.g))drawObj(c,{...s,c:0,f:s.f&~4})});
  let k0=-1;for(let r=0,gx=Math.floor(x/GC),gy=Math.floor(y/GC);r<7&&k0<0;r++)for(let b=-r;b<=r&&k0<0;b++)for(let a=-r;a<=r;a++){const u=gx+a,v=gy+b;if(u>0&&v>0&&u<GW-1&&v<GH-1&&!wall[v*GW+u]){k0=v*GW+u;break}}
  if(k0<0)return null;
  let m=flood(j=>!wall[j],k0);
  if(!m){                                           // a small gap where two lines nearly meet does not let the colour out
    const far=new Uint8Array(GW*GH).fill(255);let q=[];for(let k=0;k<wall.length;k++)if(wall[k]){far[k]=0;q.push(k)}
    for(let v=1;v<=28;v++){const z=[];for(const k of q){const a=k%GW;for(const j of[a?k-1:-1,a<GW-1?k+1:-1,k-GW,k+GW])if(j>=0&&j<far.length&&far[j]===255){far[j]=v;z.push(j)}}q=z}
    for(const R of[7,15,27]){let s=k0;if(far[s]<=R){let best=-1,bd=1e9;const gx=k0%GW,gy=Math.floor(k0/GW);for(let b=-R*2;b<=R*2;b++)for(let a=-R*2;a<=R*2;a++){const u=gx+a,v=gy+b,j=v*GW+u;if(u>0&&v>0&&u<GW&&v<GH&&far[j]>R&&a*a+b*b<bd){bd=a*a+b*b;best=j}}if(best<0)continue;s=best}
      const i=flood(j=>far[j]>R,s);if(!i)continue;
      // the inside and the outside both grow back to the lines, and meet across the gap
      const own=new Uint8Array(GW*GH);let f=[];for(let k=0;k<own.length;k++)if(far[k]>R){own[k]=i[k]?1:2;f.push(k)}
      while(f.length){const z=[];for(const k of f){const a=k%GW;for(const j of[a?k-1:-1,a<GW-1?k+1:-1,k-GW,k+GW])if(j>=0&&j<own.length&&!own[j]&&!wall[j]){own[j]=own[k];z.push(j)}}f=z}
      m=own.map(v=>v===1?1:0);break}
  }
  if(!m)return null;
  const covers=onPage().filter(s=>(s.t===2||isFill(s)||(s.t===3&&s.f&4))&&holds(s,x,y)),n=covers.some(s=>s.t===3&&!isFill(s))?1:2;
  for(let r=0;r<n;r++){const z=[];for(let k=GW+1;k<m.length-GW-1;k++)if(!m[k]&&wall[k]&&(m[k-1]===1||m[k+1]===1||m[k-GW]===1||m[k+GW]===1))z.push(k);z.forEach(k=>m[k]=1)}   // a little way under the lines, never past them
  return{m,covers};
}
// the outlines of a mask, holes included
function outlines(m,most=1100){
  const next=new Map(),V=GW+1,add=(a,b)=>{const q=next.get(a);if(q)q.push(b);else next.set(a,[b])};
  for(let y=0;y<GH;y++)for(let x=0;x<GW;x++){const k=y*GW+x;if(!m[k])continue;const a=y*V+x;
    if(!y||!m[k-GW])add(a,a+1);if(x===GW-1||!m[k+1])add(a+1,a+V+1);if(y===GH-1||!m[k+GW])add(a+V+1,a+V);if(!x||!m[k-1])add(a+V,a)}
  const out=[];
  while(next.size){const s=next.keys().next().value;let a=s,was=0;const p=[];
    do{const q=next.get(a);let n=0;if(q.length>1&&was){const right={1:V,[V]:-1,[-1]:-V,[-V]:1}[was];n=Math.max(0,q.indexOf(a+right))}const b=q.splice(n,1)[0];if(!q.length)next.delete(a);
      p.push([((a%V)+(b%V))/2*GC,(Math.floor(a/V)+Math.floor(b/V))/2*GC]);was=b-a;a=b}while(a!==s);
    let z=0;for(let k=0;k<p.length;k++){const u=p[k],v=p[(k+1)%p.length];z+=u[0]*v[1]-v[0]*u[1]}if(Math.abs(z)/2>40*GC*GC)out.push(p)}
  for(let e=1.8;e<20;e*=1.4){const r=out.map(p=>{const h=p.length>>1;return[...thin(p.slice(0,h+1),e).slice(0,-1),...thin([...p.slice(h),p[0]],e).slice(0,-1)]}).filter(p=>p.length>2);if(r.reduce((n,p)=>n+p.length,0)<most&&r.length<60)return r}
  return out.sort((a,b)=>b.length-a.length).slice(0,20).map(p=>thin(p,20)).filter(p=>p.length>2);
}
function fillOf(m,o,z,c,h=shadeNow){const l=outlines(m);if(!l.length)return null;const d=extent(l.flat());return{i:rid(),p:pg(),t:3,c,w:0,o,g:'f-fill',f:0,z,h,d,q:packed(l,d)}}
function paintAt([x,y]){
  const r=areaAt(x,y);if(!r){tip('المساحة دي مفتوحة. قفّل الخطوط حواليها الأول وبعدين لوّنها.');return}
  const {m,covers}=r,gone=[],add=[],fills=onPage().filter(isFill);let same_=false;
  for(const s of fills){const hand=s.g==='f-brush',b=solidOf(c=>drawObj(c,hand?{...s,b:1}:{...s,c:0}),sbox(s));let n=0,h=0;for(let k=0;k<b.length;k++)if(b[k]){n++;if(m[k])h++}
    if(h>=n*(hand?.6:.9)){gone.push(s);if(!hand&&s.c===potCol&&(s.h??3)===shadeNow&&gone.length===1){let a=0;for(let k=0;k<m.length;k++)a+=m[k];same_=n>a*.95}}
    else if(!hand&&potCol>15&&h>n*.02){for(let k=0;k<b.length;k++)if(m[k])b[k]=0;gone.push(s);const q=fillOf(b,s.o,s.z,s.c,s.h??3);if(q)add.push(q)}}      // one part of a bigger coloured area
  if(potCol>15){if(!gone.length){const f=covers.find(s=>s.t===3&&!isFill(s));if(f)did(run({swap:{i:f.i,s:{...f,f:f.f&~4}}}));else tip('المساحة دي مفيهاش لون.');return}}
  else{
    if(same_&&gone.length===1)return;
    const under=Math.max(0,...covers.filter(s=>!gone.includes(s)).map(s=>isFill(s)?s.o:s.o+1)),q=fillOf(m,under,1+Math.max(0,...fills.map(s=>s.z||0)),potCol);if(q)add.push(q);
  }
  add.forEach(s=>S.has(s.i)||(s.i=rid()));did(run({mix:{del:gone.map(s=>s.i),add}}));
}
/* ---------- colouring with a brush inside one closed area ---------- */
// t=3 with g 'f-brush': q and d are the area (as in 'f-fill'), b = kind of brush, l = the path in ten-thousandths of d, e = its width in ten-thousandths of the area's size, h = shade
const BR=[['املا المساحة كلها','<path d="m10 4 8 8-7 7a2 2 0 0 1-2.800 0L3 13.800A2 2 0 0 1 3 11zM3.500 12.500h14M7 1l4 4"/><path d="M20.500 15c1 1.600 1.500 2.500 1.500 3.300a1.600 1.600 0 0 1-3.200 0c0-.8.600-1.700 1.700-3.300z" fill="currentColor"/>'],
  ['فلوماستر'],['ألوان خشب'],['ألوان شمع'],['ألوان مية'],['رش'],['فرشة زيت']];
const BW=[[60,130,270],[34,70,140],[70,140,260],[110,220,400],[120,240,430],[90,180,330]];
let brushK=0,shadeNow=3,area=null,painting=null;     // area: the closed place being coloured {p,m,d,q,l}
const tint=(hex,h=3)=>{const v=[1,3,5].map(k=>parseInt(hex.slice(k,k+2),16)),to=h<3?255:0,r=h<3?(3-h)*.26:(h-3)*.2;return'#'+v.map(a=>Math.round(a+(to-a)*r).toString(16).padStart(2,'0')).join('')};
const fillCol=s=>tint(FC[s.c]||FC[0],s.h);
const tiles=new Map();
// grains are drawn once for each colour and repeated
function grain(kind,hex){
  const key=kind+hex;if(tiles.has(key))return tiles.get(key);if(tiles.size>150)tiles.clear();
  const N=128,c=document.createElement('canvas');c.width=c.height=N;const x=c.getContext('2d'),im=x.createImageData(N,N),[r,g,b]=[1,3,5].map(k=>parseInt(hex.slice(k,k+2),16));
  let z=kind.charCodeAt(0)*7919+kind.length;const rnd=()=>{z=(z+0x6D2B79F5)|0;let t=Math.imul(z^(z>>>15),1|z);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296};
  const net=n=>{const a=Array.from({length:n*n},rnd),f=N/n;return(u,v)=>{const p=u/f,q=v/f,i=Math.floor(p),j=Math.floor(q),s=p-i,t=q-j,A=(m,k)=>a[(k%n)*n+m%n];return(A(i,j)*(1-s)+A(i+1,j)*s)*(1-t)+(A(i,j+1)*(1-s)+A(i+1,j+1)*s)*t}};
  const n8=net(8),n32=net(32),n64=net(64),streak=Array.from({length:N},rnd),dens={s1:.10,s2:.22,s3:.5}[kind];
  for(let v=0;v<N;v++)for(let u=0;u<N;u++){let a;
    if(kind==='wood'){const q=streak[(u+v)%N]*.45+n64(u,v)*.35+rnd()*.2;a=q>.42?.62+q*.35:q*.7}
    else if(kind==='wax'){const q=n64(u,v)*.6+n32(u,v)*.4;a=q>.46?.95:q>.38?.6:.14}
    else if(kind==='cloud')a=.22+n8(u,v)*.6+(n32(u,v)-.5)*.2;
    else a=rnd()<dens?.55+rnd()*.45:0;
    const k=(v*N+u)*4;im.data[k]=r;im.data[k+1]=g;im.data[k+2]=b;im.data[k+3]=Math.round(clamp(a,0,1)*255)}
  x.putImageData(im,0,0);const p=x.createPattern(c,'repeat'),m={wood:5,wax:9,cloud:14}[kind]||7;p.setTransform(new DOMMatrix([m,0,0,m,0,0]));tiles.set(key,p);return p;
}
function drawBrush(c,s){
  const [x,y,w,h]=s.d,l=s.l||[],n=l.length/2;if(!s.q||!n)return;const col=fillCol(s),lw=Math.max(8,s.e/1e4*Math.sqrt(w*h));
  c.save();c.beginPath();trace(c,s);c.clip('evenodd');c.translate(x,y);c.lineCap=c.lineJoin='round';
  const p=new Path2D(),X=k=>l[k*2]/1e4*w,Y=k=>l[k*2+1]/1e4*h;p.moveTo(X(0),Y(0));
  if(n===1)p.lineTo(X(0)+1,Y(0));for(let k=1;k<n;k++)if(k<n-1)p.quadraticCurveTo(X(k),Y(k),(X(k)+X(k+1))/2,(Y(k)+Y(k+1))/2);else p.lineTo(X(k),Y(k));
  const go=(style,z,a=1)=>{c.strokeStyle=style;c.lineWidth=lw*z;c.globalAlpha=a;c.stroke(p)};
  if(s.b===2)go(grain('wood',col),1);
  else if(s.b===3)go(grain('wax',col),1);
  else if(s.b===4){c.globalCompositeOperation='multiply';go(col,1,.12);go(col,.9,.12);go(grain('cloud',col),.95,.5)}
  else if(s.b===5){go(grain('s1',col),1);go(grain('s2',col),.72);go(grain('s3',col),.42)}
  else if(s.b===6){const N=11,dark=tint(col,4),pale=tint(col,2.4);for(let k=0;k<N;k++){const u=(k/(N-1)-.5)*lw*.86;c.save();c.translate(u*.78,-u*.62);c.strokeStyle=k%4===1?dark:k%4===3?pale:col;c.lineWidth=lw/N*(k%3===0?2.1:1.5);c.globalAlpha=.94;c.stroke(p);c.restore()}}
  else go(col,1);
  c.restore();
}
// while it is being painted it lies over the page, so what belongs above it is drawn again
function overBrush(c,s){
  ink(c,s);const b=s.d;for(const q of onPage()){if(isFill(q)||q.t===1||q.o<s.o)continue;const z=sbox(q);if(z[0]<b[0]+b[2]&&z[0]+z[2]>b[0]&&z[1]<b[1]+b[3]&&z[1]+z[3]>b[1])ink(c,q)}
}
function pickArea(x,y){
  const r=areaAt(x,y);if(!r)return null;const l=outlines(r.m,500);if(!l.length)return null;const d=extent(l.flat());
  return{p:pg(),m:r.m,d,q:packed(l,d),o:Math.max(0,...r.covers.map(s=>isFill(s)?s.o:s.o+1))};
}
const inArea=(x,y)=>!!area&&area.m[Math.floor(y/GC)*GW+Math.floor(x/GC)]===1;
function areaOff(){area=null;painting=null;potBar();redrawTop()}
function brushDown(e){
  const p=at(e);let fresh=false;if(area&&area.p!==pg())area=null;
  if(!area){area=pickArea(p[0],p[1]);fresh=true;if(!area){tip('المساحة دي مفتوحة. دوس جوه شكل مقفول عشان يتحدد.');return}}
  painting={i:rid(),pts:[[p[0],p[1]]],fresh,e:BW[brushK-1][wid],at:0};potBar();
}
function brushRec(eps){
  const q=painting,[x,y,w,h]=area.d;let l=q.pts;for(let k=eps;k<60&&(k===eps||l.length>650);k*=1.5)l=thin(q.pts,k);
  return{i:q.i,p:area.p,t:3,c:Math.min(potCol,15),w:0,o:area.o,g:'f-brush',f:0,z:q.z??=1+Math.max(0,...onPage().filter(isFill).map(s=>s.z||0)),b:brushK,h:shadeNow,e:Math.round(q.e/Math.sqrt(w*h)*1e4),d:area.d,q:area.q,l:l.flatMap(p=>[Math.round((p[0]-x)/w*1e4),Math.round((p[1]-y)/h*1e4)])};
}
function brushMove(e){
  const q=painting;if(!q)return;
  for(const v of e.getCoalescedEvents?.().length?e.getCoalescedEvents():[e]){const p=at(v),a=q.pts[q.pts.length-1];if(Math.hypot(p[0]-a[0],p[1]-a[1])>6&&q.pts.length<9000)q.pts.push([p[0],p[1]])}
  if(q.pts.length>2&&others.length&&Date.now()-q.at>130){q.at=Date.now();room?.emit('live',brushRec(6))}
}
function brushUp(){
  const q=painting;if(!q)return;const a=q.pts[0],tap=Math.max(...q.pts.map(p=>Math.hypot(p[0]-a[0],p[1]-a[1])))<Math.max(40,9/box.width*W);
  const off=()=>{painting=null;room?.emit('scrap',{i:q.i})};
  if(tap&&q.fresh){off();tip('اتحددت. لوّن جواها براحتك، واللون مش هيطلع براها.');return}
  if(tap&&!inArea(...a)){off();const n=pickArea(...a);if(n)area=n;else tip('المساحة دي مفتوحة. دوس جوه شكل مقفول عشان يتحدد.');return}
  const s=brushRec(2.5),b=solidOf(c=>drawBrush(c,{...s,b:1}),s.d);painting=null;
  if(!b.some(Boolean)){room?.emit('scrap',{i:q.i});return}            // it never came inside
  addMany([s]);did({del:[s.i]});
}
function drawArea(c){
  if(!area||area.p!==pg()||tool!==POT||!brushK)return;
  if(painting&&(painting.pts.length>1||!painting.fresh))overBrush(c,brushRec(2.5));
  const s={q:area.q,d:area.d};c.save();c.beginPath();c.rect(0,0,W,H);trace(c,s);c.fillStyle='#ffffff8c';c.fill('evenodd');
  c.beginPath();trace(c,s);c.lineWidth=14;c.strokeStyle='#fff';c.stroke();c.setLineDash([46,30]);c.lineWidth=10;c.strokeStyle='#ff5a3c';c.stroke();c.restore();
}
/* its panel */
let potMin=false;
function potBar(){
  const on=tool===POT;$('potc').hidden=!on;$('bb').hidden=!on||!brushK||!area||area.p!==pg();if(!on)return;
  const room_=board.offsetLeft-($('stage').clientWidth?0:0),out=room_>=150;if(out)potMin=false;$('potc').classList.toggle('out',out);$('potc').classList.toggle('min',potMin);
  [...$('potb').children].forEach((b,k)=>b.setAttribute('aria-pressed',k===brushK&&potCol<16||(k===7&&potCol>15)));
  [...$('potk').children].forEach((b,k)=>{b.setAttribute('aria-pressed',k===potCol);b.firstChild.style.background=tint(FC[k],shadeNow)});
  $('pot1').disabled=!shadeNow;$('pot2').disabled=shadeNow>5;$('pots').style.background=tint(FC[Math.min(potCol,15)],shadeNow);
  $('potm').firstElementChild.style.background=potCol>15?'#fff':tint(FC[potCol],shadeNow);$('potm').lastElementChild.textContent=potMin?'افتح الألوان':'اخفي الألوان';$('potm').hidden=out;
}
$('potb').innerHTML=BR.map(([n,d],k)=>`<button data-k="${k}" title="${n}" aria-label="${n}">${d?`<svg viewBox="0 0 24 24">${d}</svg>`:''}</button>`).join('')+'<button data-k="7" title="شيل اللون" aria-label="شيل اللون"><svg viewBox="0 0 24 24"><path d="M12 4c3.500 4.500 5.500 7.500 5.500 10a5.500 5.500 0 0 1-11 0c0-2.500 2-5.500 5.500-10zM4 4l16 16"/></svg></button>';
for(let k=1;k<7;k++){const c=document.createElement('canvas');c.width=72;c.height=56;const x=c.getContext('2d');x.scale(.09,.09);drawBrush(x,{d:[0,0,800,622],q:[[0,0,10000,0,10000,10000,0,10000]],b:k,c:k===4?10:0,h:3,e:k===2?3000:4300,l:[1800,7200,3600,2800,5400,7000,8200,3000]});$('potb').children[k].append(c)}
$('potk').innerHTML=FC.map((c,k)=>`<button data-k="${k}" title="${FN[k]}" aria-label="${FN[k]}"><i></i></button>`).join('');
$('potb').onclick=e=>{const b=e.target.closest('button');if(!b)return;const k=+b.dataset.k;
  if(k===7){potCol=16;brushK=0;area=null;tip('دوس على أي مساحة متلوّنة عشان لونها يتشال.')}
  else{if(potCol>15)potCol=4;brushK=k;if(!k)area=null;tip(!k?'اختار لون، ودوس جوه أي مساحة مقفولة عشان تتملي.':area?`${BR[k][0]}: لوّن جوه المساحة اللي اخترتها.`:`${BR[k][0]}: دوس جوه الشكل اللي عايز تلوّنه، وبعدين لوّن براحتك.`)}ui();redrawTop()};
$('potk').onclick=e=>{const b=e.target.closest('button');if(b){potCol=+b.dataset.k;ui()}};
$('pot1').onclick=()=>{shadeNow=Math.max(0,shadeNow-1);ui()};$('pot2').onclick=()=>{shadeNow=Math.min(6,shadeNow+1);ui()};
$('potm').onclick=()=>{potMin=!potMin;ui()};$('bb1').onclick=()=>{areaOff();tip('دوس جوه الشكل اللي عايز تلوّنه.')};
$('pot').onclick=()=>{pops();menu(false);smenu(false);if(tool===POT)pick(lastInk);else{potMin=false;pick(POT);tip('اختار لون، ودوس جوه أي مساحة مقفولة تتملي. أو اختار فرشة ولوّن بإيدك.')}};

/* ---------- what belongs together: an outline, the lines that divide it, its colours, and what is written in it ---------- */
const paths=new WeakMap(),hit_=document.createElement('canvas').getContext('2d');
function pathOf(s){                                 // in the unturned box
  let p=paths.get(s);if(p)return p;p=new Path2D();const [x,y,w,h]=s.d;
  if(s.t<2){for(let k=0;k<s.d.length;k+=3)p[k?'lineTo':'moveTo'](s.d[k],s.d[k+1])}
  else if(isLine(s)){const [a,b]=ends(s.d,s.f);p.moveTo(...a);p.lineTo(...b)}
  else if(s.q)trace(p,s);
  else if(s.g?.startsWith('i-'))p.addPath(new Path2D(IC.get(s.g)||''),new DOMMatrix([w/24,0,0,h/24,x,y]));
  else if(s.g==='c-1')p.arc(x+w/2,y+h/2,w/2,s.v*RAD,(s.v+s.s)*RAD);
  else if(SH.get(s.g))SH.get(s.g)(p,x,y,Math.max(w,1),Math.max(h,1));
  else p.rect(x,y,w,h);
  if(s.t===3&&s.f&1&&!isLine(s)&&!s.q){const o=p;p=new Path2D();p.addPath(o,new DOMMatrix([-1,0,0,1,2*x+w,0]))}
  paths.set(s,p);return p;
}
const local=(s,x,y)=>s.t>1?toBox(s.d,s.r,x,y):[x,y];
const holds=(s,x,y)=>{const c=hit_;return c.isPointInPath(pathOf(s),...local(s,x,y),'evenodd')};
function touches(f,s){                              // does this line run along the edge of this coloured area?
  const c=hit_;c.lineWidth=70+(s.t<2?PW[s.w]:40);const p=pathOf(s),e=[];
  for(const a of f.q){for(let k=0;k<a.length;k+=2){const j=(k+2)%a.length,u=[a[k],a[k+1]],v=[a[j],a[j+1]],n=Math.ceil(Math.hypot((v[0]-u[0])*f.d[2],(v[1]-u[1])*f.d[3])/1e4/50)||1;for(let z=0;z<n;z++)e.push(toWorld(f.d,f.r,f.d[0]+(u[0]+(v[0]-u[0])*z/n)/1e4*f.d[2],f.d[1]+(u[1]+(v[1]-u[1])*z/n)/1e4*f.d[3]))}}
  const g=Math.ceil(e.length/150);let n=0,h=0;for(let k=0;k<e.length;k+=g){n++;if(c.isPointInStroke(p,...local(s,...e[k])))h++}return h>=Math.max(2,n*.08);
}
function family(s){
  if(s.t!==3)return[s];const all=onPage(),fills=all.filter(isFill);if(!fills.length)return[s];
  const lines=all.filter(q=>!q.t||(q.t===3&&!isFill(q))),got=new Set([s]),todo=[s];
  while(todo.length){const q=todo.pop();for(const v of isFill(q)?lines:fills)if(!got.has(v)&&(isFill(q)?touches(q,v):touches(v,q))){got.add(v);todo.push(v)}}
  if(got.size<2)return[s];const b=around([...got]);
  for(const q of all)if(!got.has(q)&&q.t!==2){const z=sbox(q);if(z[0]>b[0]&&z[1]>b[1]&&z[0]+z[2]<b[0]+b[2]&&z[1]+z[3]<b[1]+b[3])got.add(q)}
  return all.filter(q=>got.has(q));
}
// turning a whole group about its middle
function turned(s,[mx,my],a){
  const go=(x,y)=>{const q=turn(x-mx,y-my,a);return[mx+q[0],my+q[1]]};
  if(s.t<2){const d=[...s.d];for(let k=0;k<d.length;k+=3)[d[k],d[k+1]]=go(d[k],d[k+1]);return{...s,d}}
  if(isLine(s)){const [p,q]=ends(s.d,s.f),n=boxOf(go(...p),go(...q));return{...s,d:n.d,f:n.f|(s.f&4)}}
  const m=mid(s.d),n=go(...m);return{...s,d:[n[0]-s.d[2]/2,n[1]-s.d[3]/2,s.d[2],s.d[3]],r:deg_((s.r||0)+a)};
}

/* ---------- the second eraser: takes away only what it passes over ---------- */
// cut = {m: stroke id -> what is left of it, path, r}; the page changes for good when the eraser is lifted
const CR=[28,55,105];
function sliced(d,x,y,r){                           // null when nothing is touched
  const n=d.length/3,gap=(a,b)=>{const vx=d[b*3]-d[a*3],vy=d[b*3+1]-d[a*3+1],q=vx*vx+vy*vy,u=q?clamp(((x-d[a*3])*vx+(y-d[a*3+1])*vy)/q,0,1):0;return Math.hypot(x-d[a*3]-u*vx,y-d[a*3+1]-u*vy)};
  let hit=false;for(let k=0;k<Math.max(1,n-1)&&!hit;k++)hit=gap(k,Math.min(k+1,n-1))<r;if(!hit)return null;
  const out=[];let cur=[];const end=()=>{if(cur.length>5)out.push(cur);cur=[]},add=(a,b,c)=>{if(Math.hypot(a-x,b-y)<r)end();else cur.push(Math.round(a),Math.round(b),Math.round(c))};
  for(let k=0;k<n;k++){const a=k*3;
    if(k&&gap(k-1,k)<r+12){const L=Math.hypot(d[a]-d[a-3],d[a+1]-d[a-2]),m=Math.ceil(L/10);for(let j=1;j<m;j++)add(d[a-3]+(d[a]-d[a-3])*j/m,d[a-2]+(d[a+1]-d[a-2])*j/m,d[a-1]+(d[a+2]-d[a-1])*j/m)}
    add(d[a],d[a+1],d[a+2])}
  end();return out;
}
function cutStep(e){
  const q=at(e),a=cut.path[cut.path.length-1]||q;cut.path.push([q[0],q[1]]);const n=Math.ceil(Math.hypot(q[0]-a[0],q[1]-a[1])/(cut.r*.5))||1;let any=false;
  for(let k=1;k<=n;k++){const x=a[0]+(q[0]-a[0])*k/n,y=a[1]+(q[1]-a[1])*k/n;
    for(const s of S.values()){if(s.p!==pg()||s.t>1)continue;const r=cut.r+(s.t?HW:PW)[s.w]*.3,b=sbox(s);if(x<b[0]-r||y<b[1]-r||x>b[0]+b[2]+r||y>b[1]+b[3]+r)continue;
      const now=cut.m.get(s.i)||[s.d],out=[];let hit=false;for(const d of now){const z=sliced(d,x,y,r);if(z){hit=true;out.push(...z)}else out.push(d)}if(hit){cut.m.set(s.i,out);any=true}}}
  if(any)redraw();
}
const rubber=c=>{const p=cut.path;c.lineCap=c.lineJoin='round';c.lineWidth=cut.r*2;c.beginPath();p.forEach((q,k)=>c[k?'lineTo':'moveTo'](...q));if(p.length===1)c.lineTo(p[0][0]+1,p[0][1]);c.stroke()};
const region=(c,s)=>{if(s.r){const m=mid(s.d);c.translate(...m);c.rotate(s.r*RAD);c.translate(-m[0],-m[1])}c.beginPath();trace(c,s)};
function cutReach(){const b=extent(cut.path);return[b[0]-cut.r,b[1]-cut.r,b[2]+2*cut.r,b[3]+2*cut.r]}
const meet=(a,b)=>a[0]<b[0]+b[2]&&a[0]+a[2]>b[0]&&a[1]<b[1]+b[3]&&a[1]+a[3]>b[1];
function cutEnd(){
  const add=[],del=[];
  for(const [i,l] of cut.m){const s=S.get(i);if(!s)continue;del.push(i);l.forEach(d=>add.push({...s,i:rid(),d}))}
  const b=cutReach(),low=onPage().filter(s=>isFill(s)&&meet(sbox(s),b));
  if(low.length){const E=solidOf(c=>{c.strokeStyle='#000';rubber(c)},b);
    for(const s of low){
      const hand=s.g==='f-brush',z=sbox(s),paint_=hand?solidOf(c=>drawObj(c,{...s,b:1}),z):null,m=solidOf(c=>{c.save();region(c,s);c.fillStyle='#000';c.fill('evenodd');c.restore()},z),on=paint_||m;
      let hit=0,left=0;for(let k=0;k<m.length;k++){if(on[k])E[k]?hit++:left++;if(E[k])m[k]=0}
      if(hit<4)continue;del.push(s.i);if(left<12)continue;
      const q=outlines(m,900).map(p=>p.flatMap(([x,y])=>{const u=toBox(s.d,s.r,x,y);return[clamp(Math.round((u[0]-s.d[0])/s.d[2]*1e4),0,1e4),clamp(Math.round((u[1]-s.d[1])/s.d[3]*1e4),0,1e4)]}));
      if(q.length)add.push({...s,i:rid(),q})}}
  cut=null;if(del.length){did(run({mix:{del,add}}));missed=0}else{redraw();return false}
  return true;
}
function drawCut(c){
  if(!cut?.path.length)return;const b=cutReach(),low=onPage().filter(s=>isFill(s)&&meet(sbox(s),b));
  if(low.length){for(const s of low){c.save();region(c,s);c.clip('evenodd');c.setTransform(top.getTransform());c.strokeStyle='#fff';rubber(c);c.restore()}
    for(const q of onPage())if(!isFill(q)&&q.t!==1&&q.t!==2&&meet(sbox(q),b))ink(c,q);cutInk(c)}
  const p=cut.path[cut.path.length-1];c.save();c.beginPath();c.arc(...p,cut.r,0,7);c.fillStyle='#ffffffb0';c.fill();c.lineWidth=7;c.strokeStyle='#2f7fb8';c.stroke();c.restore();
}
function cutInk(c){if(cut)for(const [i,l] of cut.m){const s=S.get(i);if(s?.p===pg())l.forEach(d=>ink(c,{...s,d}))}}
const setRub=v=>{rubPart=v;pref('rub',v?'1':'0');$('rb1').setAttribute('aria-pressed',!v);$('rb2').setAttribute('aria-pressed',v);document.querySelector('#pens button[data-k="6"]').classList.toggle('part',v)};
$('rb1').onclick=()=>{setRub(false);pops()};$('rb2').onclick=()=>{setRub(true);pops();tip('امسح الحتة اللي عايزها بس. حجم الممحاة من الدواير اللي تحت.')};setRub(pref('rub')==='1');

/* ---------- the angle mark: pressed inside an angle, it finds the two lines that make it ---------- */
// t=3 with g 'a-1' 'a-2' 'a-3' (one, two or three arcs) or 'a-4' (a right angle); the middle of d is the corner,
// v = where it starts (degrees), s = how wide it is, m = 1 when the degrees are written beside it
const isAng=s=>/^a-[1-4]$/.test(s?.g||'');
const ANGS=[['a-1','زاوية بقوس'],['a-2','زاوية بقوسين'],['a-3','زاوية بتلات أقواس'],['a-4','زاوية قايمة']];
let degNow=false;
const angText=s=>s.x||(isMk(s)?'':Math.round(s.s)+'°');
function angLabel(s,c=hit_,raw){                        // where the value stands: middle, letter size, width
  if(isWord(s)){const m=mid(s.d),h=s.v*RAD,t=h+(s.up||0)*RAD,f=Math.min(s.d[2],s.d[3])/2*.6;c.font=`600 ${f}px ${FONT}`;c.textAlign='center';c.textBaseline='middle';const [w,q]=labelSize(c,s.x,f),z=f*.36+Math.abs(Math.cos(t))*w/2+Math.abs(Math.sin(t))*q*.42+(s.g==='k-l'?42:0);return[m[0]+Math.cos(h)*z,m[1]+Math.sin(h)*z,raw?f:q,w]}
  const m=mid(s.d),R=Math.min(s.d[2],s.d[3])/4,h=(s.v+s.s/2)*RAD,f=Math.max(40,R*.62);c.font=`600 ${f}px ${FONT}`;c.textAlign='center';c.textBaseline='middle';
  const [w,q]=labelSize(c,angText(s),f),t=h+(s.up||0)*RAD,z=Math.max(R*1.05+f*.95,R*1.05+f*.25+Math.abs(Math.cos(t))*w/2+Math.abs(Math.sin(t))*q/2);return[m[0]+Math.cos(h)*z,m[1]+Math.sin(h)*z,f,w];
}
const onLabel=(s,x,y)=>{if(!isWord(s)&&(!isAng(s)||!s.m))return false;const q=angLabel({...s,up:s.r}),p=toWorld(s.d,s.r,q[0],q[1]);return Math.abs(x-p[0])<q[3]/2+40&&Math.abs(y-p[1])<q[2]/2+40};
function angWith(s,t,c){                            // the same mark with other words beside it; no words: the arc alone
  t=t.replace(/\s+/g,' ').trim().slice(0,24);if(isMk(s))return t?{...s,c,x:t}:null;const m=t?1:0,k=m===(s.m||0)?1:m?2:.5,o=mid(s.d),w=s.d[2]*k,h=s.d[3]*k;
  return{...s,c,m,x:t&&t!==Math.round(s.s)+'°'?t:undefined,d:[o[0]-w/2,o[1]-h/2,w,h].map(Math.round)};
}
function openAng(s){
  if(typing)closeText(true);typing={at:mid(s.d),old:s,c:s.c,s:null,fs:0,ang:true};const t=angText(s);
  $('tx').value=t;$('tp').hidden=false;$('tok').textContent='تمام';$('tz').hidden=$('tnl').hidden=true;choose(null);showText();redraw();putPanel();
  edOpen(t.endsWith('°')?t.length-1:t.length);       // typing replaces the number and leaves its °
}
function drawAng(c,s){
  const m=mid(s.d),R=Math.min(s.d[2],s.d[3])/2/(s.m?2:1),a=s.v*RAD,b=(s.v+s.s)*RAD,lw=([12,20,34][s.w]||20)*.7,u=[Math.cos(a),Math.sin(a)],v=[Math.cos(b),Math.sin(b)];
  c.save();c.strokeStyle=c.fillStyle=COL[s.c]||COL[0];c.lineWidth=lw;c.lineCap=c.lineJoin='round';
  if(s.g==='a-4'){const q=R*.8,p=[[m[0]+u[0]*q,m[1]+u[1]*q],[m[0]+(u[0]+v[0])*q,m[1]+(u[1]+v[1])*q],[m[0]+v[0]*q,m[1]+v[1]*q]];
    if(s.f&4){c.globalAlpha=.25;c.beginPath();c.moveTo(...m);p.forEach(z=>c.lineTo(...z));c.fill();c.globalAlpha=1}c.beginPath();p.forEach((z,k)=>c[k?'lineTo':'moveTo'](...z));c.stroke()}
  else{if(s.f&4){c.globalAlpha=.25;c.beginPath();c.moveTo(...m);c.arc(...m,R,a,b);c.fill();c.globalAlpha=1}
    const n=+s.g[2],gap=Math.max(lw*1.9,R*.13);for(let k=0;k<n;k++){c.beginPath();c.arc(...m,R-k*gap,a,b);c.stroke()}}
  if(s.m){const [x,y,f]=angLabel(s,c),t=angText(s);c.translate(x,y);c.rotate(-(s.up||0)*RAD);putLabel(c,t,f)}
  c.restore();
}
// straight pieces of everything on the page, in page units
const PL={'s-rect':[[0,0],[1,0],[1,1],[0,1]],'s-round':[[0,0],[1,0],[1,1],[0,1]],'s-tri':[[.5,0],[1,1],[0,1]],'s-rtri':[[0,0],[1,1],[0,1]],'s-diamond':[[.5,0],[1,.5],[.5,1],[0,.5]],'s-para':[[.25,0],[1,0],[.75,1],[0,1]],'s-trap':[[.22,0],[.78,0],[1,1],[0,1]],'s-hexa':[[.25,0],[.75,0],[1,.5],[.75,1],[.25,1],[0,.5]],'s-pyr':[[.5,0],[0,.8],[.62,1],[1,.74]]};
PL['s-penta']=unit(ngon(5));PL['s-star']=unit(ngon(5,.4));
function segsOf(s){
  const out=[],ring=(p,shut)=>{for(let k=1;k<p.length;k++)out.push([p[k-1],p[k]]);if(shut&&p.length>2)out.push([p[p.length-1],p[0]])};
  if(s.t===0){const p=[];for(let k=0;k<s.d.length;k+=3)p.push([s.d[k],s.d[k+1]]);const q=thin(p,16);
    const r=[q[0]];for(let k=1;k<q.length;k++){const a=r[r.length-1],b=q[k],c=q[k+1];if(c&&r.length>0){const t=Math.abs(((Math.atan2(c[1]-b[1],c[0]-b[0])-Math.atan2(b[1]-a[1],b[0]-a[0]))/RAD+540)%360-180);if(t<14)continue}r.push(b)}      // a hand-drawn side stays one side
    ring(r,Math.hypot(r[0][0]-r[r.length-1][0],r[0][1]-r[r.length-1][1])<40);return out}
  if(s.t!==3||isFill(s)||isAng(s))return out;
  if(isLine(s)){out.push(ends(s.d,s.f));return out}
  const [x,y,w,h]=s.d,P=(u,v)=>toWorld(s.d,s.r,x+(s.f&1&&!s.q?1-u:u)*w,y+v*h);
  if(s.q){for(const a of s.q){const p=[];for(let k=0;k<a.length;k+=2)p.push(P(a[k]/1e4,a[k+1]/1e4));ring(thin([...p,p[0]],8).slice(0,-1),true)}return out}
  if(PL[s.g])ring(PL[s.g].map(([u,v])=>P(u,v)),true);
  else if(s.g==='s-cube'){const a=Math.min(w,h)*.28,A=a/w,B=a/h;ring([[0,B],[A,0],[1,0],[1,1-B],[1-A,1],[0,1]].map(([u,v])=>P(u,v)),true);ring([P(0,B),P(1-A,B),P(1-A,1)]);ring([P(1-A,B),P(1,0)])}
  else if(s.g==='s-table'){ring([P(0,0),P(1,0),P(1,1),P(0,1)],true);for(const k of[1/3,2/3]){ring([P(k,0),P(k,1)]);ring([P(0,k),P(1,k)])}}
  else if(s.g==='s-axes'){ring([P(0,.5),P(1,.5)]);ring([P(.5,0),P(.5,1)])}
  return out;
}
const near_=(p,[a,b])=>{const vx=b[0]-a[0],vy=b[1]-a[1],u=clamp(((p[0]-a[0])*vx+(p[1]-a[1])*vy)/(vx*vx+vy*vy||1),0,1);return Math.hypot(p[0]-a[0]-u*vx,p[1]-a[1]-u*vy)};
function angAt(P){
  const segs=onPage().flatMap(segsOf).filter(g=>Math.hypot(g[1][0]-g[0][0],g[1][1]-g[0][1])>40&&near_(P,g)<700);let best=null;
  for(let i=0;i<segs.length;i++)for(let j=i+1;j<segs.length;j++){
    const [a,b]=segs[i],[c,d]=segs[j],rx=b[0]-a[0],ry=b[1]-a[1],sx=d[0]-c[0],sy=d[1]-c[1],z=rx*sy-ry*sx;if(Math.abs(z)<1e-6*Math.hypot(rx,ry)*Math.hypot(sx,sy)+1e-9)continue;
    const t=((c[0]-a[0])*sy-(c[1]-a[1])*sx)/z,u=((c[0]-a[0])*ry-(c[1]-a[1])*rx)/z,ta=30/Math.hypot(rx,ry),tb=30/Math.hypot(sx,sy);
    if(t<-ta||t>1+ta||u<-tb||u>1+tb)continue;const X=[a[0]+t*rx,a[1]+t*ry],far=Math.hypot(P[0]-X[0],P[1]-X[1]);if(far>650||far<8||(best&&far>=best.far))continue;
    // every line through this corner gives one or two directions out of it
    const rays=[];for(const g of segs){if(near_(X,g)>22)continue;for(const e of g){const L=Math.hypot(e[0]-X[0],e[1]-X[1]);if(L<35)continue;const v=(Math.atan2(e[1]-X[1],e[0]-X[0])/RAD+360)%360,o=rays.find(q=>Math.abs((q.v-v+540)%360-180)<5);if(o)o.L=Math.max(o.L,L);else rays.push({v,L})}}
    if(rays.length<2)continue;rays.sort((p,q)=>p.v-q.v);const th=(Math.atan2(P[1]-X[1],P[0]-X[0])/RAD+360)%360;
    let k=rays.findIndex(q=>q.v>th);k=k<0?0:k;const A=rays[(k-1+rays.length)%rays.length],B=rays[k],sw=(B.v-A.v+360)%360||360;
    const L=Math.min(A.L,B.L);if(sw<4||sw>176||far>Math.max(90,Math.min(520,L*.5)))continue;best={far,X,v:A.v,s:sw,L};
  }
  return best;
}
function placeAng(P){
  const q=angAt(P);if(!q){tip('دوس جوه الزاوية قريب من الركن، في المكان اللي الخطين بيتقابلوا فيه.');return}
  const had=onPage().find(o=>isAng(o)&&Math.hypot(mid(o.d)[0]-q.X[0],mid(o.d)[1]-q.X[1])<25&&Math.abs((o.v+(o.r||0)-q.v+540)%360-180)<6&&Math.abs(o.s-q.s)<6);
  if(had){if(had.g===kindNow)openAng(had);else change(had,{g:kindNow});return}
  const R=clamp(q.far,60,Math.max(60,Math.min(260,q.L*.45))),B=R*(degNow?2:1);let s=q.s,v=q.v;
  if(kindNow==='a-4'&&Math.abs(s-90)>3)tip(`الزاوية دي ${Math.round(s)}° مش قايمة، بس اتعلّمت زي ما طلبت.`);
  adopt({...newObj(kindNow,[q.X[0]-B,q.X[1]-B,2*B,2*B]),v:Math.round(v)%360,s:Math.round(s),m:degNow?1:0});
}
// a shape that is moved takes the angle marks on its corners with it
const holds_=(s,m)=>s.g==='c-1'&&gapOf(mid(s.d),m)<25||segsOf(s).some(g=>near_(m,g)<25),hostOf=q=>{const m=mid(q.d),l=onPage().reverse().filter(s=>holds_(s,m));return(isAng(q)||q.g==='k-v')&&l.find(s=>segsOf(s).filter(g=>near_(m,g)<25).length>1)||l[0]};      // on a corner: the shape that has the corner
function withMarks(l){
  const marks=onPage().filter(q=>(isAng(q)||isMk(q))&&!l.includes(q));if(!marks.length)return l;const segs=l.flatMap(segsOf);
  const got=marks.filter(q=>{const m=mid(q.d);if(isMk(q))return l.some(s=>holds_(s,m));return segs.filter(g=>near_(m,g)<25).length>=2||segs.some(g=>near_(m,g)<25)&&l.length===1&&isLine(l[0])});
  return got.length?onPage().filter(q=>l.includes(q)||got.includes(q)):l;
}
{const box_=$('sha');for(const [g,n] of ANGS){const b=btn('','',()=>{kindNow=g;if(tool!==SHAPE)shCol=inkCol();pops();pick(SHAPE);tip('دوس جوه أي زاوية قريب من ركنها: بين خطين متقاطعين، أو جوه مثلث أو أي مضلع.')});b.title=n;b.setAttribute('aria-label',n);b.dataset.g=g;
  const c=document.createElement('canvas');c.width=c.height=88;const x=c.getContext('2d');x.scale(.088,.088);x.strokeStyle=COL[0];x.lineWidth=30;x.lineCap='round';x.beginPath();x.moveTo(880,800);x.lineTo(150,800);x.lineTo(g==='a-4'?150:560,g==='a-4'?150:180);x.stroke();
  drawAng(x,{g,c:0,w:2,v:g==='a-4'?270:303,s:g==='a-4'?90:57,m:0,d:[150-420,800-420,840,840]});b.append(c);box_.append(b)}}
const setDeg=v=>{degNow=v;$('shd').setAttribute('aria-pressed',v);$('shd').textContent=v?'بالدرجة: أيوه':'بالدرجة: لأ'};
$('shd').onclick=()=>setDeg(!degNow);setDeg(pref('deg')==='1');$('shd').addEventListener('click',()=>pref('deg',degNow?'1':'0'));

/* ---------- marks on sides and corners: equal, parallel, length, letter ---------- */
// t=3 with g 'k-1' 'k-2' 'k-3' (equal sides), 'k-4' 'k-5' (parallel), 'k-l' (length), 'k-v' (corner letter);
// the middle of d is the point on the side or the corner, v = direction of the side, or the way the words stand off it, x = the words
const MKS=[['k-1','ضلع متساوي: شرطة'],['k-2','ضلع متساوي: شرطتين'],['k-3','ضلع متساوي: تلات شرط'],['k-4','ضلع موازي: سهم'],['k-5','ضلع موازي: سهمين'],['k-l','طول الضلع'],['k-v','حرف الركن']];
const mkSort=g=>g==='k-l'?'l':g==='k-v'?'v':g<'k-4'?'e':'p';
function drawMk(c,s){
  const m=mid(s.d),h=Math.min(s.d[2],s.d[3])/2,lw=([12,20,34][s.w]||20)*.75;c.save();c.strokeStyle=c.fillStyle=COL[s.c]||COL[0];c.lineCap=c.lineJoin='round';c.lineWidth=lw;
  if(isWord(s)){const [x,y,f]=angLabel(s,c,true);c.translate(x,y);c.rotate(-(s.up||0)*RAD);putLabel(c,s.x,f)}
  else{c.translate(...m);c.rotate(s.v*RAD);const e=mkSort(s.g)==='e',n=e?+s.g[2]:+s.g[2]-3,gap=Math.max(lw*2.1,h*.36);c.beginPath();
    for(let k=0;k<n;k++){const x=(k-(n-1)/2)*gap;if(e){c.moveTo(x,-h*.52);c.lineTo(x,h*.52)}else{c.moveTo(x-h*.22,-h*.46);c.lineTo(x+h*.26,0);c.lineTo(x-h*.22,h*.46)}}c.stroke()}
  c.restore();
}
const gapOf=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
function crossing([a,b],[c,d],slack=25){            // where two pieces meet, a small gap allowed
  const rx=b[0]-a[0],ry=b[1]-a[1],sx=d[0]-c[0],sy=d[1]-c[1],z=rx*sy-ry*sx,A=Math.hypot(rx,ry),B=Math.hypot(sx,sy);if(!A||!B||Math.abs(z)<A*B*.03)return null;
  const t=((c[0]-a[0])*sy-(c[1]-a[1])*sx)/z,u=((c[0]-a[0])*ry-(c[1]-a[1])*rx)/z;return t<-slack/A||t>1+slack/A||u<-slack/B||u>1+slack/B?null:[a[0]+t*rx,a[1]+t*ry];
}
function sideAt(P){                                 // the part of a side that was pressed: from one meeting point to the next
  const segs=onPage().flatMap(segsOf).filter(g=>gapOf(...g)>40);let g=null,m=190;for(const q of segs){const v=near_(P,q);if(v<m){m=v;g=q}}if(!g)return null;
  const [a,b]=g,L=gapOf(a,b),on=p=>((p[0]-a[0])*(b[0]-a[0])+(p[1]-a[1])*(b[1]-a[1]))/L,cuts=[0,L];
  for(const q of segs){if(q===g)continue;const X=crossing(g,q);if(X){const t=on(X);if(t>45&&t<L-45&&!cuts.some(v=>Math.abs(v-t)<30))cuts.push(t)}}
  cuts.sort((x,y)=>x-y);const t=clamp(on(P),1,L-1);let k=cuts.findIndex(v=>v>t);const at_=v=>[a[0]+(b[0]-a[0])*v/L,a[1]+(b[1]-a[1])*v/L];return{a:at_(cuts[k-1]),b:at_(cuts[k]),L:cuts[k]-cuts[k-1],segs};
}
function cornerAt(P){
  const segs=onPage().flatMap(segsOf).filter(g=>gapOf(...g)>40),near=segs.filter(g=>near_(P,g)<320);let X=null,m=320;
  const see=p=>{const v=gapOf(p,P);if(v<m){m=v;X=p}};near.forEach((g,i)=>{g.forEach(see);for(let j=i+1;j<near.length;j++){const q=crossing(g,near[j]);if(q)see(q)}});onPage().forEach(s=>s.g==='c-1'&&see(mid(s.d)));if(!X)return null;
  const out=[];for(const g of segs)if(near_(X,g)<25)for(const e of g)if(gapOf(e,X)>45)out.push((Math.atan2(e[1]-X[1],e[0]-X[0])/RAD+360)%360);
  out.sort((a,b)=>a-b);let v=270,w=-1;out.forEach((a,k)=>{const s=out.length<2?360:(out[(k+1)%out.length]-a+360)%360;if(s>w){w=s;v=a+s/2}});return{X,v:Math.round(v)%360};      // the letter goes to the widest free place around the corner
}
const nextLetter=()=>{const used=new Set(onPage().filter(s=>s.g==='k-v').map(s=>s.x));for(let k=0;k<26;k++){const q=String.fromCharCode(65+k);if(!used.has(q))return q}return'A'};
function placeMk(P){
  const kind_=mkSort(kindNow),same=onPage().filter(s=>isMk(s)&&mkSort(s.g)===kind_);let X,v,h,x;
  if(kind_==='v'){const q=cornerAt(P);if(!q){tip('دوس قريب من ركن الشكل، أو من نقطة تقاطع خطين.');return}
    const had=same.find(s=>gapOf(mid(s.d),q.X)<30);if(had){openAng(had);return}X=q.X;v=q.v;h=180;x=nextLetter()}
  else{
    const q=sideAt(P);if(!q){tip('دوس على الضلع نفسه، أو قريب منه.');return}const {a,b,L}=q,on=p=>near_(p,[a,b])<30,M=[(a[0]+b[0])/2,(a[1]+b[1])/2],had=same.find(s=>on(mid(s.d)));
    if(had){if(kind_==='l')openAng(had);else if(had.g!==kindNow)change(had,{g:kindNow});else choose(had.i);return}
    let an=Math.atan2(b[1]-a[1],b[0]-a[0])/RAD;const ux=(b[0]-a[0])/L,uy=(b[1]-a[1])/L;
    if(kind_==='l'){const side=(P[0]-M[0])*-uy+(P[1]-M[1])*ux;let n=side;       // on the side that was pressed; right on the line: away from the rest of the shape
      if(Math.abs(side)<35){n=0;for(const g of q.segs)for(const e of g)if(gapOf(e,M)<1600)n-=Math.sign(Math.round(((e[0]-M[0])*-uy+(e[1]-M[1])*ux)/20));n||=-1}
      X=M;v=an+(n>0?90:-90);h=180;x=String(Math.round(L/125*10)/10)}
    else{h=clamp(L*.2,60,100);if(kind_==='p'){an=((an%180)+180)%180;if(an>135)an-=180}        // parallel sides point the same way
      const by=onPage().find(s=>isMk(s)&&!isWord(s)&&gapOf(mid(s.d),M)<40),o=by&&L>330?130:0;X=[M[0]+ux*o,M[1]+uy*o];v=an}
  }
  adopt({...newObj(kindNow,[X[0]-h,X[1]-h,2*h,2*h],0),f:0,v:((Math.round(v)%360)+360)%360,...(x?{x}:{})});
}

/* ---------- lines catch corners, middles and centres ---------- */
let snapOn=true,snapC={};
function snapPts(skip){
  const key=[hash,S.size,pg(),skip].join('|');if(snapC.key===key)return snapC.p;const p=[],segs=[];
  for(const s of onPage()){if(s.i===skip)continue;if(s.g==='c-1'||s.g==='s-oval')p.push(mid(s.d));const g=segsOf(s);if(s.t===0&&g.length>8)continue;for(const q of g)if(gapOf(...q)>150){segs.push(q);p.push(q[0],q[1])}}
  for(const [a,b] of segs)p.push([(a[0]+b[0])/2,(a[1]+b[1])/2]);
  if(segs.length<120)for(let i=0;i<segs.length;i++)for(let j=i+1;j<segs.length;j++){const X=crossing(segs[i],segs[j],5);if(X)p.push(X)}
  snapC={key,p};return p;
}
function snapTo(q,skip){                            // the caught point, or null
  snapDot=null;if(!snapOn)return null;let m=Math.max(55,(kind_==='touch'?18:12)/box.width*W),r=null;for(const p of snapPts(skip)){const v=gapOf(p,q);if(v<m){m=v;r=p}}
  if(r){snapDot=r=r.map(Math.round)}return r;
}
const setSnap=v=>{snapOn=v;pref('snap',v?'1':'0');$('shn').setAttribute('aria-pressed',v);$('shn').textContent=v?'لزق في الأركان: أيوه':'لزق في الأركان: لأ'};

/* ---------- compass: 'c-1' = circle or arc; the middle of d is the centre, v = start, s = width in degrees ---------- */
// comp = {m,R,v}: the arc waits for its second drag
function drawComp(c,s){
  const m=mid(s.d),R=s.d[2]/2,a=s.v*RAD,b=(s.v+s.s)*RAD;c.save();c.strokeStyle=c.fillStyle=COL[s.c]||COL[0];c.lineWidth=[12,20,34][s.w]||20;c.lineCap='round';c.beginPath();c.arc(...m,R,a,b);
  if(s.f&4&&s.s>359){c.globalAlpha=.25;c.fill();c.globalAlpha=1}c.stroke();c.beginPath();c.arc(...m,16,0,7);c.fill();c.restore();
}
const compBox=(m,R)=>[m[0]-R,m[1]-R,2*R,2*R].map(Math.round),dirOf=(m,p)=>(Math.atan2(p[1]-m[1],p[0]-m[0])/RAD+360)%360;
function compDown(e){
  const q=at(e);if(comp&&comp.p!==pg())comp=null;
  if(comp){comp.last=dirOf(comp.m,q);comp.sw=0;comp.go=true;making={...newObj('c-1',compBox(comp.m,comp.R)),v:Math.round(comp.v)%360,s:1};making.f=0;return}
  const m=snapTo(q)||[q[0],q[1]];making={...newObj('c-1',compBox(m,1)),v:0,s:360,m,R:0};if(kindNow==='c-2')making.f=0;
}
function compMove(e){
  const q=at(e);if(!making)return;
  if(comp?.go){const a=dirOf(comp.m,q);comp.sw=clamp(comp.sw+(a-comp.last+540)%360-180,-360,360);comp.last=a;const w=Math.round(Math.abs(comp.sw))||1;making.s=w;making.v=Math.round(comp.sw<0?comp.v-w+360:comp.v)%360;return}
  const z=snapTo(q),p=z||q;let R=gapOf(making.m,p);const n=Math.round(R/62.5)*62.5;if(!z&&n&&Math.abs(R-n)<14)R=n;making.R=Math.min(R,W/2);making.at=[p[0],p[1]];making.d=compBox(making.m,making.R);
}
function compUp(){
  const g=making;making=null;if(!g)return;const {m,R,at:_,...s}=g;
  if(comp?.go){const c=comp;comp=null;if(Math.abs(c.sw)<3){comp={...c,go:false};return}if(s.s>=355){s.s=360;s.v=0}adopt(s);return}
  if(kindNow==='c-2'){if(R<40){tip('حط المركز واسحب لحد أول القوس، وبعدين اسحب تاني عشان ترسمه.');return}comp={p:pg(),m,R,v:dirOf(m,g.at)};tip('دلوقتي اسحب في اتجاه القوس لحد نهايته.');return}
  if(R<40)s.d=compBox(m,375);adopt(s);
}
function drawGuide(c){
  const lab=(R,x,y)=>{const t=String(Math.round(R/12.5)/10);c.font=`600 100px ${FONT}`;c.textAlign='center';c.textBaseline='middle';c.direction='ltr';c.lineWidth=24;c.strokeStyle='#fff';c.setLineDash([]);c.strokeText(t,x,y);c.fillStyle='#b3260c';c.fillText(t,x,y)},g=making?.m&&making.R>40?{m:making.m,R:making.R,e:making.at}:comp&&comp.p===pg()?{m:comp.m,R:comp.R,e:[comp.m[0]+Math.cos(comp.v*RAD)*comp.R,comp.m[1]+Math.sin(comp.v*RAD)*comp.R]}:null;
  c.save();if(g){c.strokeStyle='#ff5a3c';c.lineWidth=8;c.setLineDash([30,22]);c.beginPath();c.moveTo(...g.m);c.lineTo(...g.e);c.stroke();lab(g.R,(g.m[0]+g.e[0])/2,(g.m[1]+g.e[1])/2-70);if(comp){c.fillStyle='#ff5a3c';for(const p of[g.m,g.e]){c.beginPath();c.arc(...p,26,0,7);c.fill()}}}
  if(snapDot&&(pid!==null)){c.setLineDash([]);c.strokeStyle='#ff5a3c';c.lineWidth=12;c.beginPath();c.arc(...snapDot,46,0,7);c.stroke()}c.restore();
}

/* ---------- geometric copies: similar, mirrored, turned, shifted; the original stays ---------- */
// xf = {k:'sim'|'ref'|'rot'|'mov', l:[records], wait:true while a press on the board is expected}
const num=t=>{t=String(t).replace(/[٠-٩]/g,d=>'٠١٢٣٤٥٦٧٨٩'.indexOf(d)).replace(/[٫،,]/g,'.').trim();const m=t.match(/^(-?\d+(?:\.\d+)?)\s*\/\s*(\d+(?:\.\d+)?)$/);return m?m[1]/m[2]:/^-?\d+(\.\d+)?$/.test(t)?+t:NaN};
const round1=v=>Math.round(v*10)/10,deg_=v=>Math.round((((v%360)+360)%360)*100)/100%360;
const primed=s=>s.g==='k-v'&&s.x.length<20?{...s,x:s.x+'′'}:s;
const moved=(s,x,y)=>({...s,d:s.t<2?s.d.map((v,k)=>k%3===2?v:v+(k%3?y:x)):[s.d[0]+x,s.d[1]+y,s.d[2],s.d[3]]});
function scaled(s,z){                               // the shape grows; its letters and marks keep their size
  if(s.t<2)return{...s,d:s.d.map((v,k)=>k%3===2?v:v*z)};
  if(isMk(s)||isAng(s)||s.t===4){const m=mid(s.d),q=moved(s,m[0]*(z-1),m[1]*(z-1)),t=s.g==='k-l'&&s.x.match(/^(\d+(?:\.\d+)?)(\s*[a-zء-ي]{0,4})$/i);if(t)q.x=String(Math.round(t[1]*z*100)/100)+t[2];return q}
  return{...s,d:s.d.map(v=>v*z)};
}
function mirrored(s,a,th){                          // about the line through a in direction th
  const go=(x,y)=>{const q=turn(x-a[0],y-a[1],-th);const r=turn(q[0],-q[1],th);return[a[0]+r[0],a[1]+r[1]]},D=2*th,r=s.r||0;
  if(s.t<2){const d=[...s.d];for(let k=0;k<d.length;k+=3)[d[k],d[k+1]]=go(d[k],d[k+1]);return{...s,d}}
  if(isLine(s)){const [p,q]=ends(s.d,s.f),n=boxOf(go(...p),go(...q));return{...s,d:n.d,f:n.f|(s.f&4)}}
  const m=mid(s.d),n=go(...m),q=moved(s,n[0]-m[0],n[1]-m[1]);if(s.t!==3)return q;
  if(isAng(s)||s.g==='c-1')return{...q,r:0,v:Math.round(deg_(D-s.v-r-s.s))%360};
  if(isMk(s))return{...q,r:0,v:Math.round(deg_(D-s.v-r))%360};
  const flip=p=>p.map((v,k)=>k%2?v:1e4-v);if(s.q)q.q=s.q.map(flip);else q.f=s.f^1;if(s.l)q.l=flip(s.l);q.r=deg_(D-r+180);return q;
}
function putCopies(l,said){
  const b=around(l);if(b[0]<-60||b[1]<-60||b[0]+b[2]>W+60||b[1]+b[3]>H+60){tip('النسخة هتطلع بره الصفحة. حرّك الشكل أو قلّل الرقم وجرّب تاني.');return false}
  const n=l.map(s=>({...primed(s),i:rid(),p:pg(),o:++order,d:s.d.map((v,k)=>s.t<2?(k%3===2?v:clamp(Math.round(v),0,k%3?H:W)):Math.round(v))}));
  n.forEach(s=>{if(!s.r)delete s.r});addMany(n);did({del:n.map(s=>s.i)});xfOff();pick(MOVE);autoMove=false;chooseMany(n.map(s=>s.i));tip(said);return true;
}
const xfList=()=>{const l=picked();if(l.length!==1)return l;const h=isMk(l[0])||isAng(l[0])?hostOf(l[0]):l[0];return h?withMarks(family(h)):l};
function similar(k){
  if(!(k>0)){tip('اكتب معامل التشابه رقم أكبر من صفر، زي 1.5 أو 2/3.');return}
  const l=xf.l.map(s=>scaled(s,k)),b=around(l),most=Math.min((W-80)/b[2],(H-80)/b[3]);if(most<1){tip(`النسخة أكبر من الصفحة. أكبر معامل ينفع هنا ${Math.floor(k*most*10)/10}، أو صغّر الأصل الأول.`);return}
  const busy_=onPage().map(sbox);let best=null;                        // the emptiest place, at its true size
  for(let y=40;y<=H-40-b[3]+1;y+=60)for(let x=40;x<=W-40-b[2]+1;x+=60){let v=0;for(const q of busy_){const w=Math.min(q[0]+q[2],x+b[2]+50)-Math.max(q[0],x-50),h=Math.min(q[1]+q[3],y+b[3]+50)-Math.max(q[1],y-50);if(w>0&&h>0)v+=w*h}v+=gapOf([x,y],[xf.b[0],xf.b[1]])*.01;if(!best||v<best.v)best={v,x,y}}
  putCopies(l.map(s=>moved(s,best.x-b[0],best.y-b[1])),`نسخة مشابهة بمعامل ${Math.round(k*100)/100}. اسحبها للمكان اللي عايزه.`);
}
function xfTap(P){
  if(xf.k==='rot'){const X=snapTo(P)||[P[0],P[1]];snapDot=null;const a=num($('xang').value)*(xf.cw?1:-1);putCopies(xf.l.map(s=>turned(s,X,a)),'النسخة اتلفّت حوالين النقطة، والأصل مكانه.');return}
  if(xf.ax==='line'){const q=sideAt(P);if(!q){tip('دوس على خط أو ضلع مرسوم عشان يبقى هو محور الانعكاس.');return}putCopies(xf.l.map(s=>mirrored(s,q.a,Math.atan2(q.b[1]-q.a[1],q.b[0]-q.a[0])/RAD)),'دي صورة الشكل بالانعكاس.')}
  else putCopies(xf.l.map(s=>mirrored(s,P,xf.ax==='v'?90:0)),'دي صورة الشكل بالانعكاس.');
}
function xfShow(k){xf.k=k;xf.wait=false;for(const b of $('xt').children)b.setAttribute('aria-pressed',b.dataset.k===k);for(const q of['sim','ref','rot','mov'])$('x-'+q).hidden=q!==k}
function xfOff(){xf=null;$('xf').hidden=true}
const xfWait=t=>{xf.wait=true;$('xf').hidden=true;tip(t)};
$('xfb').onclick=()=>{const l=xfList();if(!l.length)return;xf={l,b:around(l),cw:false,wait:false};$('xf').hidden=false;xfShow('sim')};
$('xt').onclick=e=>{const b=e.target.closest('button');if(b)xfShow(b.dataset.k)};$('xno').onclick=xfOff;
$('xgo').onclick=()=>similar(num($('xk').value));$('xk').onkeydown=e=>{if(e.key==='Enter')$('xgo').click()};
for(const [id,ax,t] of[['xr1','line','دوس على الخط أو الضلع اللي هينعكس عليه.'],['xr2','v','دوس على المكان اللي هيعدّي فيه المحور الرأسي.'],['xr3','h','دوس على المكان اللي هيعدّي فيه المحور الأفقي.']])$(id).onclick=()=>{xf.ax=ax;xfWait(t)};
$('xq').onclick=e=>{const b=e.target.closest('button');if(b)$('xang').value=b.dataset.k};
$('xcw').onclick=()=>{xf.cw=!xf.cw;$('xcw').textContent=xf.cw?'مع عقارب الساعة':'عكس عقارب الساعة'};
$('xg2').onclick=()=>{if(!num($('xang').value)){tip('اكتب زاوية الدوران بالدرجات.');return}xfWait('دوس على مركز الدوران. لو قريب من ركن هيلزق فيه.')};
$('xg3').onclick=()=>{const x=num($('xx').value||0),y=num($('xy').value||0);if(!(x||y)||isNaN(x+y)){tip('اكتب عدد المربعات. السالب معناه شمال أو تحت.');return}putCopies(xf.l.map(s=>moved(s,x*125,-y*125)),'النسخة اتنقلت، والأصل مكانه.')};

/* ---------- symbols for typed text ---------- */
const SYM='∠ △ ° ⊥ ∥ ≅ ∼ ≡ ≠ ≈ ± × ÷ √ ∛ π θ α β γ Δ ∞ ≤ ≥ ² ³ ½ ⌒ → ↔ ∴ ∵ ∈ ∉ ⊂ ∪ ∩ ∅ □ ○ ′ ″'.split(' ');
$('tsym').innerHTML=SYM.map(q=>`<button type="button">${q}</button>`).join('');
$('tsym').onclick=e=>{const b=e.target.closest('button');if(!b)return;if(!rawMode){edText(b.textContent);return}const t=$('tx');t.setRangeText(b.textContent,t.selectionStart,t.selectionEnd,'end');showText();t.focus({preventScroll:true})};
$('tm').onclick=e=>{const b=e.target.closest('[data-k]');if(!b)return;if(!rawMode){edPut(b.dataset.k);return}const t=$('tx'),a=t.selectionStart,q=t.value.slice(a,t.selectionEnd),k=b.dataset.k,p=k==='f'?'{':k+'{';t.setRangeText(p+q+(k==='f'?'/}':'}'),a,t.selectionEnd,'end');const at_=a+p.length+q.length+(k==='f'&&q?1:0);t.setSelectionRange(at_,at_);showText();t.focus({preventScroll:true})};
$('tsb').onclick=()=>{const o=$('tsym').hidden;$('tsym').hidden=$('tm').hidden=!o;$('tsb').setAttribute('aria-pressed',o);pref('sym',o?'1':'0');putPanel();edBack()};
if(pref('sym')==='1'){$('tsym').hidden=$('tm').hidden=false;$('tsb').setAttribute('aria-pressed',true)}

/* ---------- text typed on the board ---------- */
// type 4: x=the words, d=[x,y,width,height]; the letters take their size from the height of the box
const FS=[115,180,290],LH=1.42,FONT='Alexandria,Tahoma,"Segoe UI",sans-serif',arab=t=>/[\u0590-\u08ff\ufb1d-\ufefc]/.test(t);
const setFont=(c,fs)=>{c.font=`500 ${fs}px ${FONT}`};
const words=t=>String(t??'').replace(/[\u0000-\u0009\u000b-\u001f\u007f]/g,' ').slice(0,600);
/* ---------- stacked fractions, roots and powers in typed text ---------- */
// written as {a/b}, √{a} and ^{a}; anything not closed stays plain letters
const hasMath=t=>/[{]/.test(t)&&/[}]/.test(t),mTrees=new Map();
function mTree(t){
  let r=mTrees.get(t);if(r)return r;if(mTrees.size>600)mTrees.clear();
  const shut=new Map(),cut_=new Map(),st=[];for(let k=0;k<t.length;k++){if(t[k]==='{')st.push(k);else if(t[k]==='}'&&st.length)shut.set(st.pop(),k);else if(t[k]==='/'&&st.length&&!cut_.has(st[st.length-1]))cut_.set(st[st.length-1],k)}
  const go=(a,b,deep)=>{const out=[];let w='';const add=n=>{if(w)out.push(w);w='';out.push(n)};
    for(let i=a;i<b;i++){const op=(t[i]==='√'||t[i]==='^')&&t[i+1]==='{'?t[i]:t[i]==='{'?'f':'',k=op==='f'?i:i+1,e=op?shut.get(k):0;
      if(op&&e&&deep<8&&(op!=='f'||cut_.has(k))){if(op==='f'){const c=cut_.get(k);add({k:'f',a:go(k+1,c,deep+1),d:go(c+1,e,deep+1)})}else add({k:op,a:go(k+1,e,deep+1)});i=e}else w+=t[i]}
    if(w)out.push(w);return mPairs(out)};
  mTrees.set(t,r=go(0,t.length,0));return r;
}
function mPairs(l){
  if(!l.some(q=>typeof q!=='string'))return l;const st=[{a:[]}],top_=()=>st[st.length-1].a,add=q=>{const a=top_();if(typeof q==='string'&&typeof a[a.length-1]==='string')a[a.length-1]+=q;else if(q!=='')a.push(q)};
  for(const q of l){if(typeof q!=='string'){add(q);continue}
    for(const t of q.split(/([()\[\]])/)){
      if(t==='('||t==='[')st.push({l:t,a:[]});
      else if((t===')'||t===']')&&st.length>1&&st[st.length-1].l===(t===')'?'(':'[')){const g=st.pop();if(g.a.some(v=>typeof v!=='string'))add({k:'(',l:g.l,r:t,a:g.a});else{add(g.l);g.a.forEach(add);add(t)}}
      else add(t)}}
  while(st.length>1){const g=st.pop();add(g.l);g.a.forEach(add)}return st[0].a;
}
const mLift=(u,f)=>Math.max(f*.42,u-f*.18);
const mArab=n=>n.some(q=>typeof q==='string'?arab(q):mArab(q.a)||(!!q.d&&mArab(q.d)));
let mW=500;const mSet=(c,f)=>{c.font=`${mW} ${f}px ${FONT}`};
function mSize(c,n,f,was=.6*f){                              // width, and how far it goes above and below its middle
  if(Array.isArray(n)){let w=0,u=.6*f,d=.6*f,was=.6*f;for(const q of n){const z=mSize(c,q,f,was);was=z[1];w+=z[0];u=Math.max(u,z[1]);d=Math.max(d,z[2])}return[w,u,d]}
  if(typeof n==='string'){mSet(c,f);return[c.measureText(n).width,.6*f,.6*f]}
  if(n.k==='f'){const a=mSize(c,n.a,f*.8),b=mSize(c,n.d,f*.8);return[Math.max(a[0],b[0],f*.4)+f*.35,a[1]+a[2]+f*.06,b[1]+b[2]+f*.06]}
  if(n.k==='√'){const a=mSize(c,n.a,f*.95);return[a[0]+f*.8,a[1]+f*.14,a[2]]}
  if(n.k==='('){const a=mSize(c,n.a,f);return[a[0]+f*.72,a[1]+f*.04,a[2]+f*.04]}
  const a=mSize(c,n.a,f*.62),v=mLift(was,f);return[a[0]+f*.05,a[1]+v,Math.max(0,a[2]-v)];
}
function mDraw(c,n,x,y,f,rtl,was=.6*f){                      // x = left edge, y = the middle
  if(Array.isArray(n)){let p=rtl?x+mSize(c,n,f)[0]:x,was=.6*f;for(const q of n){const z=mSize(c,q,f,was),w=z[0];if(rtl)p-=w;mDraw(c,q,p,y,f,rtl,was);was=z[1];if(!rtl)p+=w}return}
  if(typeof n==='string'){mSet(c,f);c.direction=rtl?'rtl':'ltr';c.textAlign='left';c.textBaseline='middle';c.fillText(n,x,y);return}
  const w=mSize(c,n,f)[0];c.lineWidth=Math.max(3,f*.055);c.lineCap=c.lineJoin='round';
  if(n.k==='f'){const a=mSize(c,n.a,f*.8),b=mSize(c,n.d,f*.8);mDraw(c,n.a,x+(w-a[0])/2,y-f*.03-a[2],f*.8,mArab(n.a));mDraw(c,n.d,x+(w-b[0])/2,y+f*.09+b[1],f*.8,mArab(n.d));c.beginPath();c.moveTo(x+f*.08,y);c.lineTo(x+w-f*.08,y);c.stroke()}
  else if(n.k==='√'){const a=mSize(c,n.a,f*.95),r=mArab(n.a),X=v=>r?x+w-v:x+v,t=y-a[1]-f*.02;mDraw(c,n.a,r?x+f*.1:x+f*.66,y+f*.03,f*.95,r);
    c.beginPath();c.moveTo(X(f*.06),y+f*.12);c.lineTo(X(f*.2),y+f*.02);c.lineTo(X(f*.36),y+a[2]*.85);c.lineTo(X(f*.58),t);c.lineTo(X(w-f*.06),t);c.stroke()}
  else if(n.k==='('){const a=mSize(c,n.a,f),t=y-a[1],b=y+a[2],sq=n.l==='[';mDraw(c,n.a,x+f*.36,y,f,rtl);c.lineWidth=Math.max(3,f*.075);
    for(const [e,i] of[[x+f*.08,x+f*.28],[x+w-f*.08,x+w-f*.28]]){c.beginPath();c.moveTo(i,t);if(sq){c.lineTo(e,t);c.lineTo(e,b)}else c.bezierCurveTo(e-(i-e)*.05,t+(b-t)*.28,e-(i-e)*.05,t+(b-t)*.72,i,b);if(sq)c.lineTo(i,b);c.stroke()}}
  else mDraw(c,n.a,x,y-mLift(was,f),f*.62,mArab(n.a));
}
const lineH=q=>{if(!hasMath(q))return LH;const z=mSize(hit_,mTree(q),100);return Math.max(LH,(z[1]+z[2])/100+.22)};
const unitsOf=t=>t.split('\n').reduce((n,q)=>n+lineH(q),0);
function putLabel(c,t,f){                           // a short value, centred on 0,0
  if(!hasMath(t)){c.direction=arab(t)?'rtl':'ltr';c.fillText(t,0,0);return}
  mW=600;const n=mTree(t),z=mSize(c,n,f);c.strokeStyle=c.fillStyle;mDraw(c,n,-z[0]/2,(z[1]-z[2])/2,f,mArab(n));mW=500;
}
function labelSize(c,t,f){if(!hasMath(t))return[c.measureText(t).width,f];mW=600;const z=mSize(c,mTree(t),f);mW=500;return[z[0],Math.max(f,z[1]+z[2])]}
function drawText(c,s){
  const L=s.x.split('\n'),[x,y,w,h]=s.d,fs=h/unitsOf(s.x);let top_=y;c.fillStyle=c.strokeStyle=COL[s.c]||COL[0];
  for(const q of L){const r=arab(q)||(!/[a-z]/i.test(q)&&arab(s.x)),u=lineH(q);
    if(hasMath(q)){const n=mTree(q),z=mSize(c,n,fs);mDraw(c,n,r?x+w-z[0]:x,top_+(u*fs-z[1]-z[2])/2+z[1],fs,r)}
    else{setFont(c,fs);c.textBaseline='middle';c.direction=r?'rtl':'ltr';c.textAlign=r?'right':'left';c.fillText(q,r?x+w:x,top_+u*fs*.54,w)}
    top_+=u*fs}
}
function textSize(t,fs){const L=t.split('\n'),u=unitsOf(t);let w=60;for(const q of L){if(hasMath(q))w=Math.max(w,mSize(base,mTree(q),fs)[0]);else{setFont(base,fs);w=Math.max(w,base.measureText(q||' ').width)}}w+=fs*.06;const k=Math.min(1,(W-120)/w,(H-120)/(u*fs));return[w*k,u*fs*k]}
let tSize=1;
function openText(at_,old){
  if(typing)closeText(true);
  typing={at:at_,old:old||null,c:old?old.c:shCol,s:null,fs:old?old.d[3]/unitsOf(old.x):FS[tSize]};
  $('tx').value=old?old.x:'';$('tp').hidden=false;$('tz').hidden=$('tnl').hidden=false;$('tok').textContent=old?'تمام':'حط النص';if(old)choose(null);showText();redraw();putPanel();edOpen($('tx').value.length);
}
// the panel keeps off the words: under them when they are high on the screen (above the tablet's keyboard), else at the top
function putPanel(){
  if(!typing)return;const v=window.visualViewport,h=v?v.height:innerHeight,o=v?v.offsetTop:0,r=$('board').getBoundingClientRect(),p=$('tp').offsetHeight,y=r.top+(typing.old?typing.old.d[1]+typing.old.d[3]/2:typing.at[1])/H*r.height;
  $('tp').style.top=Math.round(o+(y-o<h/2?Math.max(8,h-p-10):62))+'px';
}
window.visualViewport?.addEventListener('resize',putPanel);
function showText(){
  if(!typing)return;const t=words($('tx').value).replace(/\s+$/,'');
  document.querySelectorAll('#tz button').forEach((b,k)=>b.setAttribute('aria-pressed',Math.abs(FS[k]-typing.fs)<2));[...$('tc').children].forEach((b,k)=>b.setAttribute('aria-pressed',k===typing.c));
  if(typing.ang)typing.s=angWith(typing.old,t,typing.c);
  else if(!t)typing.s=null;
  else{const [w,h]=textSize(t,typing.fs),o=typing.old;let x,y;
    if(o){x=arab(o.x)?o.d[0]+o.d[2]-w:o.d[0];y=o.d[1]}else{x=arab(t)?typing.at[0]-w:typing.at[0];y=typing.at[1]-typing.fs*lineH(t.split('\n')[0])/2}
    const d=o?.r?[x,y,w,h]:[clamp(x,20,Math.max(20,W-w-20)),clamp(y,20,Math.max(20,H-h-20)),w,h];
    typing.s={t:4,p:pg(),x:t,c:typing.c,w:0,d:d.map(Math.round),...(o?.r?{r:o.r}:{})}}
  redrawTop();
}
function closeText(keep_){
  const q=typing;if(!q)return;typing=null;$('tp').hidden=true;$('tx').blur();document.activeElement?.closest?.('#te')&&document.activeElement.blur();
  if(q.ang){const o=q.old,n=q.s;if(S.has(o.i)){if(keep_&&!n)did({add:delMany([o.i])});else if(keep_&&n&&(n.x!==o.x||n.c!==o.c||(n.m||0)!==(o.m||0)))change(o,{x:n.x,c:n.c,m:n.m,d:n.d});else choose(o.i)}redraw();redrawTop();return}
  if(keep_){
    if(q.old&&S.has(q.old.i)){if(!q.s)did({add:delMany([q.old.i])});else if(q.s.x!==q.old.x||q.s.c!==q.old.c||Math.abs(q.s.d[3]-q.old.d[3])>2)change(q.old,{x:q.s.x,c:q.s.c,d:q.s.d});else choose(q.old.i)}
    else if(q.s)adopt({i:rid(),o:++order,...q.s});
  }else if(q.old)choose(q.old.i);
  redraw();redrawTop();
}
$('tx').oninput=showText;
$('tx').onkeydown=e=>{e.stopPropagation();if(e.key==='Enter'&&!e.shiftKey&&!e.isComposing){e.preventDefault();closeText(true)}else if(e.key==='Escape'){e.preventDefault();closeText(false)}};
$('tok').onclick=()=>closeText(true);$('tno').onclick=()=>closeText(false);
$('tnl').onclick=()=>{if(!rawMode){edLine();return}const t=$('tx');t.setRangeText('\n',t.selectionStart,t.selectionEnd,'end');showText();t.focus()};
$('tz').onclick=e=>{const b=e.target.closest('button');if(b&&typing){tSize=+b.dataset.k;typing.fs=FS[tSize];showText()}};
$('tc').innerHTML=COL.slice(0,5).map((c,k)=>`<button type="button" data-k="${k}" aria-label="${TOOLS[k][0]}"><i style="background:${c}"></i></button>`).join('');
$('tc').onclick=e=>{const b=e.target.closest('button');if(b&&typing){shCol=typing.c=+b.dataset.k;showText()}};
$('tp').addEventListener('pointerdown',e=>{if(!e.target.closest('#tx,#te'))e.preventDefault()});        // the keyboard stays open while its buttons are used
$('txb').onclick=()=>{pops();menu(false);smenu(false);if(tool===TEXT){pick(lastInk);return}shCol=inkCol();pick(TEXT);tip('دوس على المكان اللي عايز تكتب فيه.')};
const editIt=s=>hasVal(s)?openAng(s):openText(null,s);
$('ped').onclick=()=>{const s=S.get(sel);if(s?.t===4||hasVal(s))editIt(s)};
document.fonts?.load?.(`500 100px Alexandria`,'أب ab').then(()=>{fl.key='';redraw()}).catch(()=>{});

for(const [g,n] of MKS){const b=btn('','',()=>{kindNow=g;if(tool!==SHAPE)shCol=inkCol();pops();pick(SHAPE);tip(g==='k-v'?'دوس قريب من كل ركن، والحروف بتنزل بالترتيب. دوسة تانية تعدّل الحرف.':g==='k-l'?'دوس جنب الضلع من الناحية اللي عايز الرقم فيها. دوسة تانية تعدّله.':'دوس على كل ضلع عايز تعلّمه.')});b.title=n;b.setAttribute('aria-label',n);b.dataset.g=g;
  const c=document.createElement('canvas');c.width=c.height=88;const x=c.getContext('2d');x.scale(.088,.088);x.strokeStyle=COL[0];x.lineWidth=30;x.lineCap='round';x.beginPath();
  if(g==='k-v'){x.moveTo(250,900);x.lineTo(500,480);x.lineTo(750,900)}else{const y=g==='k-l'?700:500;x.moveTo(90,y);x.lineTo(910,y)}x.stroke();
  const w=isWord({g}),q=w?430:260;drawMk(x,{g,c:0,w:2,v:w?270:0,x:g==='k-v'?'A':'5',d:g==='k-v'?[500-q,480-q,2*q,2*q]:g==='k-l'?[500-q,700-q,2*q,2*q]:[500-q,500-q,2*q,2*q]});b.append(c);$('shk').append(b)}
setSnap(pref('snap')!=='0');$('shn').onclick=()=>setSnap(!snapOn);
for(const [g,n,a] of[['c-1','دايرة بالبرجل',[0,360]],['c-2','قوس بالبرجل',[200,140]]]){const b=btn('','',()=>{kindNow=g;if(tool!==SHAPE)shCol=inkCol();pops();pick(SHAPE);tip(g==='c-1'?'حط القلم على المركز، واسحب لحد نص القطر اللي عايزه.':'حط القلم على المركز واسحب لحد أول القوس. وبعدها اسحب تاني عشان ترسمه.')});b.title=n;b.setAttribute('aria-label',n);b.dataset.g=g;
  const c=document.createElement('canvas');c.width=c.height=88;const x=c.getContext('2d');x.scale(.088,.088);const y=g==='c-1'?500:680;drawComp(x,{c:0,w:2,f:0,v:a[0],s:a[1],d:[500-370,y-370,740,740]});x.lineWidth=20;x.setLineDash([50,40]);x.beginPath();x.moveTo(500,y);x.lineTo(500+370*Math.cos(-.6),y+370*Math.sin(-.6));x.stroke();b.append(c);$('shl').append(b)}
/* ---------- the writing box with places to fill: fractions, roots and powers look as they will on the board ---------- */
// #tx always holds the plain form ({a/b}, √{a}, ^{a}); #te shows it. The first way of writing stays behind the {} button
const ZW='\u200b',bare=t=>t.replace(/\u200b/g,'').replace(/\u00a0/g,' ');let rawMode=false;
const isM=n=>n?.nodeType===1&&n.dataset.m,slots=m=>[...m.querySelectorAll('.ms')].filter(q=>q.parentElement===m);
function edSer(h){
  let r='';for(const n of h.childNodes){
    if(n.nodeType===3)r+=bare(n.data);else if(n.nodeName==='BR')r+='\n';
    else if(isM(n)){const p=slots(n).map(q=>edSer(q).replace(/\n/g,' ')).map(q=>q.trim()?q:'');r+=n.dataset.m==='f'?`{${p[0]}/${p[1]}}`:`${n.dataset.m}{${p[0]}}`}
    else r+=(n.nodeName==='DIV'&&r?'\n':'')+edSer(n)}
  return r;
}
const typed=t=>t.replace(/[{}]/g,'');               // what is typed inside a place
function mNode(k,parts=[]){
  const m=document.createElement('span');m.className='mm m'+(k==='f'?'f':k==='^'?'p':'r');m.contentEditable='false';m.dataset.m=k;
  for(let i=0;i<(k==='f'?2:1);i++){const q=document.createElement('span');q.className='ms';q.contentEditable='true';q.dir='auto';q.setAttribute('role','textbox');q.setAttribute('aria-label',k==='f'?(i?'المقام':'البسط'):k==='^'?'الأس':'تحت الجذر');q.enterKeyHint='next';if(parts[i])q.append(...[].concat(parts[i]));m.append(q)}
  return m;
}
const edNodes=n=>n.flatMap(q=>typeof q==='string'?q.split('\n').flatMap((t,k)=>k?[document.createElement('br'),t]:[t]).filter(t=>t!=='').map(t=>typeof t==='string'?document.createTextNode(t):t):q.k==='('?[document.createTextNode(q.l),...edNodes(q.a),document.createTextNode(q.r)]:[document.createTextNode(ZW),mNode(q.k,[edNodes(q.a),...(q.d?[edNodes(q.d)]:[])]),document.createTextNode(ZW)]);
function edLook(){for(const q of [$('te'),...$('te').querySelectorAll('.ms')]){const e=!q.querySelector('.mm')&&bare(q.textContent)==='';if(e&&q.childNodes.length&&q!==document.activeElement)q.replaceChildren();q.classList.toggle('e',e)}}
const edSync=()=>{$('tx').value=edSer($('te'));edLook();showText()};
const edFill=()=>{$('te').replaceChildren(...edNodes(mTree($('tx').value)));edLook()};
const edHost=()=>{const a=document.activeElement;return a&&$('te').contains(a)?a:null};
function caret(h,node,off){                         // put the caret in place h; without a node: at its end (or start when off is 0)
  if(document.activeElement!==h)h.focus({preventScroll:true});const r=document.createRange(),s=getSelection();
  if(node)r.setStart(node,off);else{r.selectNodeContents(h);r.collapse(off===0)}r.collapse(true);s.removeAllRanges();s.addRange(r);
}
const upHost=m=>m.parentElement.closest('.ms')||$('te');
function outOf(m,fwd){                              // the caret goes just outside m
  const h=upHost(m);let t=fwd?m.nextSibling:m.previousSibling;if(t?.nodeType!==3||(fwd?t.data[0]!==ZW:t.data[t.data.length-1]!==ZW)){t=document.createTextNode(ZW);fwd?m.after(t):m.before(t)}
  caret(h,t,fwd?1:t.data.length-1);
}
function beside(h,fwd){                             // what the caret touches: 'edge' of the place, a fraction/root/power, or null
  const s=getSelection();if(!s.rangeCount||!s.isCollapsed)return null;let n=s.anchorNode,o=s.anchorOffset;if(!h.contains(n))return null;
  if(n.nodeType===3){if(bare(fwd?n.data.slice(o):n.data.slice(0,o)))return null;n=fwd?n.nextSibling:n.previousSibling}
  else n=fwd?n.childNodes[o]:n.childNodes[o-1];
  while(n&&n.nodeType===3&&!bare(n.data))n=fwd?n.nextSibling:n.previousSibling;
  if(!n||(fwd&&n.nodeName==='BR'&&!n.nextSibling&&h!==$('te')))return'edge';return isM(n)?n:null;
}
function step(h,fwd){                               // true when the move was handled here
  const b=beside(h,fwd);if(!b)return false;
  if(b!=='edge'){const q=slots(b);caret(fwd?q[0]:q[q.length-1],null,fwd?0:1);return true}
  if(h===$('te'))return false;const m=h.parentElement,q=slots(m),k=q.indexOf(h)+(fwd?1:-1);if(q[k])caret(q[k],null,fwd?0:1);else outOf(m,fwd);return true;
}
function rubBack(h){                                // backspace beside or inside a structure
  const b=beside(h,false);if(!b)return false;
  if(b==='edge'){if(h===$('te'))return false;const m=h.parentElement;
    if(!bare(m.textContent)&&!m.querySelector('.ms .mm')){outOf(m,true);m.remove();edSync()}else step(h,false);return true}
  const q=slots(b);if(!bare(b.textContent)&&!b.querySelector('.ms .mm')){outOf(b,true);b.remove();edSync()}else caret(q[q.length-1],null,1);return true;
}
function edPut(k){                                  // a new fraction, root or power; what was selected goes inside it
  let h=edHost();if(!h){caret($('te'));h=$('te')}const s=getSelection(),r=s.rangeCount&&h.contains(s.anchorNode)?s.getRangeAt(0):null;if(!r){caret(h);return edPut(k)}
  const f=r.extractContents();for(const q of f.querySelectorAll('br'))q.remove();const had=bare(f.textContent)!=='',m=mNode(k,had?[[...f.childNodes]]:[]);
  r.insertNode(m);if(m.nextSibling?.nodeType!==3||m.nextSibling.data[0]!==ZW)m.after(ZW);if(m.previousSibling?.nodeType!==3||!m.previousSibling.data)m.before(ZW);
  const q=slots(m);caret(had&&q[1]?q[1]:q[0]);edSync();
}
function edText(t){const h=edHost();if(!h)caret($('te'));document.execCommand('insertText',false,h&&h!==$('te')?typed(t):t);edSync()}
function edLine(){const h=edHost();if(h&&h!==$('te')){let m=h.parentElement;while(upHost(m)!==$('te'))m=upHost(m).parentElement;outOf(m,true)}else if(!h)caret($('te'));
  const r=getSelection().getRangeAt(0),b=document.createElement('br');r.deleteContents();r.insertNode(b);let t=b.nextSibling;if(!t||(t.nodeType===3&&!t.data)){t=document.createTextNode(ZW);b.after(t)}caret($('te'),t.nodeType===3?t:$('te'),t.nodeType===3?(t.data[0]===ZW?1:0):[...$('te').childNodes].indexOf(t));edSync()}
function edNext(h){if(h===$('te'))closeText(true);else step_(h)}
const step_=h=>{const m=h.parentElement,q=slots(m),k=q.indexOf(h);if(q[k+1])caret(q[k+1]);else outOf(m,true)};
function edOpen(sel){                               // sel: how many letters from the start are selected
  if(rawMode){$('tx').focus({preventScroll:true});$('tx').setSelectionRange(0,sel);return}
  edFill();const e=$('te');caret(e);const f=e.firstChild;if(sel&&f){const r=document.createRange();if(e.childNodes.length===1&&f.nodeType===3){r.setStart(f,0);r.setEnd(f,Math.min(sel,f.data.length))}else r.selectNodeContents(e);const s=getSelection();s.removeAllRanges();s.addRange(r)}
}
const edBack=()=>{if(rawMode)$('tx').focus({preventScroll:true});else if(!edHost())caret($('te'))};
$('te').addEventListener('input',edSync);$('te').addEventListener('focusout',()=>setTimeout(edLook));
$('te').addEventListener('beforeinput',e=>{
  const h=edHost(),t=e.inputType;if(!h)return;
  if(t==='insertParagraph'||t==='insertLineBreak'){e.preventDefault();t==='insertLineBreak'?edLine():edNext(h)}
  else if(t==='deleteContentBackward'&&e.cancelable){if(rubBack(h))e.preventDefault()}
  else if(t.startsWith('format')||t==='historyUndo'||t==='historyRedo'||t==='insertFromDrop')e.preventDefault();
  else if(t==='insertText'&&!e.isComposing&&e.data==='^'){e.preventDefault();edPut('^')}
  else if(t==='insertText'&&h!==$('te')&&/[{}]/.test(e.data||''))e.preventDefault();
  else if(t==='insertText'&&e.data==='/'&&h.parentElement.dataset.m==='f'&&slots(h.parentElement)[0]===h){e.preventDefault();caret(slots(h.parentElement)[1])}      // a slash goes down to the lower place
});
$('te').addEventListener('keydown',e=>{
  e.stopPropagation();const h=edHost();if(!h||e.isComposing)return;
  if(e.key==='Enter'){e.preventDefault();e.shiftKey?edLine():edNext(h)}
  else if(e.key==='Escape'){e.preventDefault();closeText(false)}
  else if(e.key==='Tab'&&h!==$('te')){e.preventDefault();step_(h)}
  else if(e.key==='Backspace'&&!e.ctrlKey){if(rubBack(h))e.preventDefault()}
  else if((e.key==='ArrowLeft'||e.key==='ArrowRight')&&!e.shiftKey&&!e.ctrlKey){const rtl=getComputedStyle(h).direction==='rtl';if(step(h,(e.key==='ArrowRight')!==rtl))e.preventDefault()}
  else if((e.key==='ArrowUp'||e.key==='ArrowDown')&&h.parentElement.dataset.m==='f'){const q=slots(h.parentElement)[e.key==='ArrowUp'?0:1];if(q!==h){e.preventDefault();caret(q)}}
});
$('te').addEventListener('paste',e=>{e.preventDefault();e.stopPropagation();edText((e.clipboardData?.getData('text/plain')||'').slice(0,600).replace(/\s*\r?\n\s*/g,' '))});
const setRaw=v=>{rawMode=v;pref('raw',v?'1':'0');$('te').hidden=v;$('tx').hidden=!v;$('traw').setAttribute('aria-pressed',v)};
$('traw').onclick=()=>{setRaw(!rawMode);if(!rawMode)edFill();edBack();putPanel()};setRaw(pref('raw')==='1');

/* ---------- a box around several things at once ---------- */
// grp = ids picked with the box: writing, pictures, shapes, icons and text alike
const boxes=new WeakMap();
function sbox(s){
  let b=boxes.get(s);if(b)return b;
  if(s.t>1)b=spread(s.d,s.r);
  else{let x=1e9,y=1e9,r=-1e9,t=-1e9;const m=(s.t?HW:PW)[s.w]/2;for(let k=0;k<s.d.length;k+=3){x=Math.min(x,s.d[k]);r=Math.max(r,s.d[k]);y=Math.min(y,s.d[k+1]);t=Math.max(t,s.d[k+1])}b=[x-m,y-m,r-x+2*m,t-y+2*m]}
  boxes.set(s,b);return b;
}
const around=l=>{const b=l.map(sbox),x=Math.min(...b.map(q=>q[0])),y=Math.min(...b.map(q=>q[1]));return[x,y,Math.max(...b.map(q=>q[0]+q[2]))-x,Math.max(...b.map(q=>q[1]+q[3]))-y]};
const members=()=>grp?[...grp].map(i=>S.get(i)).filter(Boolean).sort(byOrder):[];
function chooseMany(ids){sel=null;grp=ids.length?new Set(ids):null;bar();redrawTop()}
// counted in when at least half of it is inside
function caught(s,[x,y,w,h]){
  const has=(a,b)=>a>=x&&a<=x+w&&b>=y&&b<=y+h;
  if(s.t<2||isLine(s)){const p=s.t<2?s.d.length/3:9;let n=0;if(s.t<2)for(let k=0;k<s.d.length;k+=3)n+=has(s.d[k],s.d[k+1]);else{const [a,b]=ends(s.d,s.f);for(let k=0;k<9;k++)n+=has(a[0]+(b[0]-a[0])*k/8,a[1]+(b[1]-a[1])*k/8)}return n>=p/2}
  const b=sbox(s),ow=Math.min(b[0]+b[2],x+w)-Math.max(b[0],x),oh=Math.min(b[1]+b[3],y+h)-Math.max(b[1],y);return ow>0&&oh>0&&ow*oh>=b[2]*b[3]/2;
}
const near=(s,x,y)=>{if(s.t>1)return false;const R=60+(s.t?HW:PW)[s.w]/2;for(let k=0;k<s.d.length;k+=3)if(Math.hypot(s.d[k]-x,s.d[k+1]-y)<R)return true;return false};
const GP=34,gframe=b=>[b[0]-GP,b[1]-GP,b[2]+2*GP,b[3]+2*GP];
function startBox(e){
  if(startGroup(e))return;const p=at(e);
  chooseMany([]);lasso={a:p,b:p};
}
const gspin=f=>{const [q,d]=spinAt([f[0]+GP,f[1]+GP,f[2]-2*GP,f[3]-2*GP],0);return[[q[0],q[1]+(d?GP:-GP)],d]};
function startGroup(e){
  const p=at(e),l=members();
  if(l.length&&l[0].p===pg()){
    const b=around(l),f=gframe(b),R=Math.max(90,22/box.width*W),k=COR.findIndex(([a,c])=>Math.hypot(p[0]-f[0]-a*f[2],p[1]-f[1]-c*f[3])<R);
    const [h,flip]=gspin(f);if(Math.hypot(p[0]-h[0],p[1]-h[1])<R){gmove={l,b,k:4,p,z:1,x:0,y:0,a:0,flip,ids:new Set(grp)};redraw();return true}
    if(k>=0||(p[0]>f[0]&&p[0]<f[0]+f[2]&&p[1]>f[1]&&p[1]<f[1]+f[3])){gmove={l,b,k,p,z:1,x:0,y:0,a:0,again:true,ids:new Set(grp)};redraw();return true}
  }
  return false;
}
function growBox(e){
  const p=at(e);if(lasso){lasso.b=p;return}if(!gmove)return;const g=gmove,[x,y,w,h]=g.b;
  if(g.k===4){let v=Math.atan2(p[1]-y-h/2,p[0]-x-w/2)/RAD+90+(g.flip?180:0);v=((v%360)+360)%360;const n=Math.round(v/15)*15;if(Math.abs(v-n)<(n%45?2.5:5))v=n;g.a=Math.round(v)%360;return}
  if(g.k<0){g.x=w>W?0:clamp(p[0]-g.p[0],-x,W-x-w);g.y=h>H?0:clamp(p[1]-g.p[1],-y,H-y-h);return}
  const [cx,cy]=COR[g.k],fx=cx?x:x+w,fy=cy?y:y+h,far=Math.hypot(w,h)+GP*2.8;let z=((p[0]-fx)*(cx?1:-1)*w+(p[1]-fy)*(cy?1:-1)*h)/(w*w+h*h||1)*Math.hypot(w,h)/far;
  z=clamp(z,.15,Math.min(8,(cx?W-fx:fx)/Math.max(w,1),(cy?H-fy:fy)/Math.max(h,1)));g.z=z;g.x=fx*(1-z);g.y=fy*(1-z);        // everything is placed at p*z+(x,y)
}
const shifted=(s,z,x,y)=>s.t<2?{...s,d:s.d.map((v,k)=>k%3===2?v:clamp(Math.round(v*z+(k%3?y:x)),0,k%3?H:W))}:{...s,d:[s.d[0]*z+x,s.d[1]*z+y,s.d[2]*z,s.d[3]*z].map(Math.round)};
const changeMany=(l,f)=>{const op=run({gswap:{ids:l.map(s=>s.i),items:l.map(f)}});did(op);chooseMany(op.gswap.ids)};
function endBox(){
  if(lasso){
    const q=boxOf(lasso.a,lasso.b).d;lasso=null;
    if(Math.max(q[2],q[3])<50){const [x,y]=q,s=picAt(x,y)||onPage().reverse().find(v=>near(v,x,y));chooseMany(s?[s.i]:[]);if(!s)tip('اسحب مربع حوالين الحاجات اللي عايز تختارها.');return}
    const l=onPage().filter(s=>caught(s,q));chooseMany(l.map(s=>s.i));if(!l.length)tip('مفيش حاجة جوه المربع. اسحبه حوالين الكتابة أو الصور كلها.');return;
  }
  const g=gmove;gmove=null;if(!g)return;
  if(g.a){const o=mid(g.b),l=g.l.filter(s=>S.has(s.i)),n=l.map(s=>turned(s,o,g.a)),b=around(n),z=Math.min(1,W/b[2],H/b[3]),x=clamp(b[0]+b[2]/2-b[2]*z/2,0,W-b[2]*z),y=clamp(b[1]+b[3]/2-b[3]*z/2,0,H-b[3]*z),to=new Map(l.map((s,k)=>[s,n[k]]));
    changeMany(l,s=>shifted(to.get(s),z,x-b[0]*z,y-b[1]*z));redraw();redrawTop();return}
  if(tool===MOVE&&g.again&&g.k<0&&Math.hypot(g.x,g.y)<8){const s=picAt(...g.p);if(s){choose(s.i);redraw();return}}      // pressed again without moving: only the piece under the finger
  if(Math.abs(g.x)>2||Math.abs(g.y)>2||Math.abs(g.z-1)>.005)changeMany(g.l.filter(s=>S.has(s.i)),s=>shifted(s,g.z,g.x,g.y));
  redraw();redrawTop();
}
function drawBox(c){
  if(typing?.s)drawObj(c,typing.s);
  if(lasso){const q=boxOf(lasso.a,lasso.b).d;c.save();c.fillStyle='#1457d918';c.fillRect(...q);c.strokeStyle='#1457d9';c.lineWidth=9;c.setLineDash([34,24]);c.strokeRect(...q);c.restore()}
  if(gmove){c.save();if(gmove.a){const m=mid(gmove.b);c.translate(...m);c.rotate(gmove.a*RAD);c.translate(-m[0],-m[1])}c.translate(gmove.x,gmove.y);c.scale(gmove.z,gmove.z);gmove.l.forEach(s=>ink(c,s));c.restore()}
  const l=gmove?gmove.l:members().filter(s=>s.p===pg());if(!l.length)return;
  const b=around(l),g=gmove||{z:1,x:0,y:0},f=gframe([b[0]*g.z+g.x,b[1]*g.z+g.y,b[2]*g.z,b[3]*g.z]);
  c.save();if(g.a){const m=mid(g.b);c.translate(...m);c.rotate(g.a*RAD);c.translate(-m[0],-m[1])}
  const [h,dn]=gmove?.k===4?[[f[0]+f[2]/2,gmove.flip?f[1]+f[3]+210:f[1]-210],gmove.flip]:gspin(f);
  c.strokeStyle='#1457d9';c.lineWidth=9;c.setLineDash([34,24]);c.strokeRect(...f);c.setLineDash([]);c.beginPath();c.moveTo(f[0]+f[2]/2,dn?f[1]+f[3]:f[1]);c.lineTo(...h);c.stroke();c.fillStyle='#ff5a3c';c.strokeStyle='#fff';c.lineWidth=12;c.beginPath();c.arc(...h,58,0,7);c.fill();c.stroke();c.beginPath();c.arc(...h,27,-.6,4.2);c.stroke();c.strokeStyle='#1457d9';c.setLineDash([]);c.fillStyle='#fff';c.lineWidth=12;for(const [p,q] of COR){c.beginPath();c.arc(f[0]+p*f[2],f[1]+q*f[3],40,0,7);c.fill();c.stroke()}c.restore();
}
$('mq').onclick=()=>{if(tool===LASSO)pick(lastInk);else{pick(LASSO);if(!onPage().length)tip('الصفحة فاضية. مفيش حاجة تختارها.');else tip('اسحب مربع حوالين الحاجات اللي عايز تختارها.')}};

/* ---------- copy, cut and paste: one thing or many, on any page, in any lesson, from either device ---------- */
let clip=null;
const picked=()=>grp?members():S.has(sel)?[S.get(sel)]:[];
const strip=s=>{const q={...s};delete q.i;delete q.p;delete q.o;return q};
function setClip(c){
  clip=null;
  if(c&&Array.isArray(c.l)&&/^[0-9a-f-]{36}$/.test(c.b)){
    const l=[];for(const q of c.l.slice(0,3000)){if(!q||!Array.isArray(q.d))continue;const s={...clean({...q,i:'0000000'}),d:q.d.map(v=>int(v,q.t>1?-W:0,W))};if(s.t<2)s.d.length-=s.d.length%3;if(okPic(s)&&s.d.length)l.push(strip(s))}
    if(l.length)clip={l,b:c.b,p:int(c.p,0,999),n:0,away:false};
  }
  $('pst').hidden=!clip;
}
function copyPic(){
  const l=picked();if(!l.length)return 0;const c={l:l.map(strip),b:B,p:pg()};setClip(c);
  if(JSON.stringify(c).length<90000)room?.emit('clip',c);return l.length;                     // too much for one message: it stays on this device
}
addEventListener('blur',()=>{if(clip)clip.away=true});          // something newer may have been copied in another program
const wipePicked=()=>{const l=picked();if(l.length)did({add:delMany(l.map(s=>s.i))});choose(null)};
$('copp').onclick=()=>{if(copyPic())tip('اتنسخ. روح للصفحة اللي عايزها ودوس «لصق».')};
$('cutp').onclick=()=>{if(copyPic()){wipePicked();tip('اتقصّ. روح للصفحة اللي عايزها ودوس «لصق».')}};
$('delp').onclick=wipePicked;
let pasting=false;
async function pastePic(){
  if(!clip||!B||pasting)return;pasting=true;const c=clip,b=B;
  try{
    const files=new Map();
    if(c.b!==b)for(const s of c.l)if(s.t===2&&!files.has(s.u)){                               // another lesson gets its own copy of each picture file
      const path=uid+'/'+c.b+'/'+s.u;let blob=null;try{blob=await(await(await caches.open(IMGC)).match(location.origin+'/sabora-img/'+path))?.blob()}catch{}
      if(!blob)blob=(await sb.storage.from('sabora').download(path)).data;if(!blob)throw 0;if(b!==B)return;
      const u=rid()+rid(),pic=await decode(blob);await(await caches.open(IMGC)).put(ckey(u),new Response(blob,{headers:{'content-type':blob.type}}));
      imgs.set(u,{pic,ready:Promise.resolve()});files.set(s.u,u);upQ.push(upath(u));upSave();sendFiles();
    }
    // the same place when it is free here, else the nearest free space, else a step away from the original
    const box_=around(c.l.map(s=>({...s}))),hit=onPage().some(s=>{const q=sbox(s);return q[0]<box_[0]+box_[2]&&q[0]+q[2]>box_[0]&&q[1]<box_[1]+box_[3]&&q[1]+q[3]>box_[1]});
    let z=1,x=0,y=0;
    if(hit){const q=box_[2]>60&&box_[3]>60?findSpot(box_[2]/box_[3],box_[2],box_[3]):null;c.n++;
      if(q){z=q[2]/box_[2];x=q[0]-box_[0]*z;y=q[1]-box_[1]*z}else{x=clamp(130*c.n,-box_[0],Math.max(-box_[0],W-box_[0]-box_[2]));y=clamp(130*c.n,-box_[1],Math.max(-box_[1],H-box_[1]-box_[3]))}}
    const l=c.l.map(s=>({...shifted(s,z,x,y),i:rid(),p:pg(),o:++order,...(files.has(s.u)?{u:files.get(s.u)}:{})}));
    addMany(l);did({del:l.map(s=>s.i)});
    if(l.length===1&&l[0].t>1){pick(MOVE);autoMove=true;choose(l[0].i)}else{pick(LASSO);chooseMany(l.map(s=>s.i))}
    tip('اتلصق. اسحبه للمكان اللي عايزه.');
  }catch{tip('ما قدرتش ألصق. انسخ تاني وجرّب.')}finally{pasting=false}
}
$('pst').onclick=pastePic;
addEventListener('keydown',e=>{
  if(/INPUT|TEXTAREA/.test(e.target.tagName)||!B)return;const c=e.ctrlKey||e.metaKey;
  if(c&&e.code==='KeyA'&&role==='lap'&&$('gate').hidden){const l=onPage();if(l.length){e.preventDefault();pick(LASSO);chooseMany(l.map(s=>s.i))}return}
  if(!sel&&!grp)return;const mv={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[e.key],s=S.get(sel);
  if(e.key==='Delete'||e.key==='Backspace'){e.preventDefault();wipePicked()}
  else if(c&&e.code==='KeyC'&&!String(getSelection())){e.preventDefault();$('copp').click()}
  else if(c&&e.code==='KeyX'){e.preventDefault();$('cutp').click()}
  else if(e.key==='Enter'&&!free&&(s?.t===4||hasVal(s))){e.preventDefault();editIt(s)}
  else if(mv&&!c){e.preventDefault();const n=e.shiftKey?100:25;
    if(s)change(s,{d:inside([s.d[0]+mv[0]*n,s.d[1]+mv[1]*n,s.d[2],s.d[3]],s.r).map(Math.round)});
    else{const l=members(),b=around(l);changeMany(l,q=>shifted(q,1,clamp(mv[0]*n,-b[0],Math.max(-b[0],W-b[0]-b[2])),clamp(mv[1]*n,-b[1],Math.max(-b[1],H-b[1]-b[3]))))}}
});
let tipT;const tip=t=>{note(t);clearTimeout(tipT);tipT=setTimeout(()=>{if($('note').textContent===t)note('')},5000)};

/* ---------- snapshot of the open file ---------- */
let tabV=null;
const wait=ms=>new Promise(r=>setTimeout(r,ms));
const own=d=>['vid','scr','img','pdf'].includes(d.k);
// where each drawable thing is on the screen: [source, its box on screen, its size in pixels]
function layers(d){
  const fitBox=(el,w,h)=>{const r=el.getBoundingClientRect(),k=Math.min(r.width/w,r.height/h);return{x:r.left+(r.width-w*k)/2,y:r.top+(r.height-h*k)/2,w:w*k,h:h*k}};
  if(d.k==='img'){const m=d.el.querySelector('img');return[[m,fitBox(m,m.naturalWidth,m.naturalHeight),m.naturalWidth]]}
  if(d.k==='pdf')return[...d.el.querySelectorAll('.pp canvas')].map(c=>{const r=c.getBoundingClientRect();return[c,{x:r.left,y:r.top,w:r.width,h:r.height},c.width]});
  const v=d.v||d.el.querySelector('video');return v?.videoWidth?[[v,fitBox(v,v.videoWidth,v.videoHeight),v.videoWidth]]:[];
}
function compose(ls,area){
  const hit=ls.map(([s,b,n])=>{const x=Math.max(b.x,area.x),y=Math.max(b.y,area.y),r=Math.min(b.x+b.w,area.x+area.w),t=Math.min(b.y+b.h,area.y+area.h);return r-x>4&&t-y>4?{s,b,k:n/b.w,x,y,r,t}:null}).filter(Boolean);
  if(!hit.length)return null;
  const x=Math.min(...hit.map(q=>q.x)),y=Math.min(...hit.map(q=>q.y)),r=Math.max(...hit.map(q=>q.r)),t=Math.max(...hit.map(q=>q.t)),k=clamp(Math.max(...hit.map(q=>q.k)),1,4);
  const c=document.createElement('canvas');c.width=Math.round((r-x)*k);c.height=Math.round((t-y)*k);const g=c.getContext('2d');g.fillStyle='#fff';g.fillRect(0,0,c.width,c.height);
  for(const q of hit)g.drawImage(q.s,(q.x-q.b.x)*q.k,(q.y-q.b.y)*q.k,(q.r-q.x)*q.k,(q.t-q.y)*q.k,(q.x-x)*k,(q.y-y)*k,(q.r-q.x)*k,(q.t-q.y)*k);
  return c;
}
// web pages and YouTube cannot be read directly: the browser asks once to share this tab, and the picture is cut from it
async function tabFrame(){
  if(!tabV){
    const st=await navigator.mediaDevices.getDisplayMedia({video:{displaySurface:'browser'},audio:false,preferCurrentTab:true,selfBrowserSurface:'include',surfaceSwitching:'exclude'}),tr=st.getVideoTracks()[0];
    if(tr.getSettings().displaySurface&&tr.getSettings().displaySurface!=='browser'){tr.stop();throw Error('surface')}
    const v=document.createElement('video');v.muted=true;v.playsInline=true;v.srcObject=st;await v.play();tabV=v;tr.onended=()=>{tabV=null};await wait(700);
  }
  await wait(200);return[[tabV,{x:0,y:0,w:innerWidth,h:innerHeight},tabV.videoWidth]];
}
const paneBox=()=>{const r=$('docs').getBoundingClientRect();return{x:r.left,y:r.top,w:r.width,h:r.height}};
async function snap(part){   // part: fractions of the pane, or nothing for all of it
  const d=docs[act];if(!d)return;if(d.wait){tip('افتح الملف على اللابتوب الأول.');return}
  try{
    note('');
    const ls=own(d)?layers(d):await tabFrame(),p=paneBox(),a=part?{x:p.x+part.x*p.w,y:p.y+part.y*p.h,w:part.w*p.w,h:part.h*p.h}:p,c=compose(ls,a);
    if(!c){tip('مفيش حاجة ظاهرة آخد لها لقطة. استنى الملف يفتح وجرّب تاني.');return}
    await putPic(c);
  }catch(e){
    if(e?.name==='NotAllowedError')tip('اللقطة اتلغت. المتصفح لازم ياخد موافقتك الأول عشان يصوّر المواقع.');
    else if(e?.message==='surface')tip('اختار «هذا التبويب» أو «This tab» من الرسالة، مش نافذة تانية.');
    else tip('اللقطة ما نفعتش. جرّب تاني.');
  }
}
let cut_=null;
const cutOff=()=>{cut_=null;$('crop').hidden=true;$('cbox').hidden=true};
$('snap').onclick=()=>{if(!$('crop').hidden){cutOff();return}$('crop').hidden=false;$('cbox').hidden=true};
$('crop').onpointerdown=e=>{e.preventDefault();$('crop').setPointerCapture(e.pointerId);const r=$('crop').getBoundingClientRect();cut_={r,x:e.clientX-r.left,y:e.clientY-r.top,w:0,h:0}};
$('crop').onpointermove=e=>{if(!cut_)return;const x=clamp(e.clientX-cut_.r.left,0,cut_.r.width),y=clamp(e.clientY-cut_.r.top,0,cut_.r.height);cut_.b={x:Math.min(x,cut_.x),y:Math.min(y,cut_.y),w:Math.abs(x-cut_.x),h:Math.abs(y-cut_.y)};
  const b=cut_.b;$('cbox').hidden=false;$('cbox').style.cssText=`left:${b.x}px;top:${b.y}px;width:${b.w}px;height:${b.h}px`};
$('crop').onpointerup=()=>{if(!cut_)return;const{b,r}=cut_,big=b&&b.w>24&&b.h>24;cutOff();snap(big?{x:b.x/r.width,y:b.y/r.height,w:b.w/r.width,h:b.h/r.height}:null)};
$('crop').onpointercancel=cutOff;

/* ---------- saving to a file ---------- */
const FW=2400,FH=1800;
async function pageJpeg(p){
  await Promise.all([...S.values()].filter(s=>s.t===2&&s.p===p).map(s=>Promise.race([getImg(s.u).ready,wait(12000)])));
  const c=document.createElement('canvas');c.width=FW;c.height=FH;const x=c.getContext('2d');x.scale(FW/W,FH/H);x.imageSmoothingQuality='high';paint(x,p);return c;
}
const toBlob=(c,t,q)=>new Promise(r=>c.toBlob(r,t,q));
function give(blob,name){const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download=name.replace(/[\\/:*?"<>|]/g,' ');document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),60000)}
function pdfOf(jpgs){   // one 4:3 landscape page for each picture
  const en=new TextEncoder(),out=[],at=[];let n=0;const add=v=>{const b=typeof v==='string'?en.encode(v):v;out.push(b);n+=b.length};
  const obj=(k,...v)=>{at[k]=n;add(k+' 0 obj\n');v.forEach(add);add('\nendobj\n')},PW_=842,PH_=631.5,kids=jpgs.map((_,i)=>3+i*3+' 0 R').join(' ');
  add('%PDF-1.4\n');add(new Uint8Array([37,226,227,207,211,10]));
  obj(1,'<</Type/Catalog/Pages 2 0 R>>');obj(2,`<</Type/Pages/Count ${jpgs.length}/Kids[${kids}]>>`);
  jpgs.forEach((j,i)=>{const k=3+i*3,s=`q ${PW_} 0 0 ${PH_} 0 0 cm /I Do Q`;
    obj(k,`<</Type/Page/Parent 2 0 R/MediaBox[0 0 ${PW_} ${PH_}]/Resources<</XObject<</I ${k+1} 0 R>>>>/Contents ${k+2} 0 R>>`);
    obj(k+1,`<</Type/XObject/Subtype/Image/Width ${FW}/Height ${FH}/ColorSpace/DeviceRGB/BitsPerComponent 8/Filter/DCTDecode/Length ${j.length}>>\nstream\n`,j,'\nendstream');
    obj(k+2,`<</Length ${s.length}>>\nstream\n${s}\nendstream`)});
  const x=n,m=3+jpgs.length*3;add(`xref\n0 ${m}\n0000000000 65535 f \n`);for(let k=1;k<m;k++)add(String(at[k]).padStart(10,'0')+' 00000 n \n');
  add(`trailer\n<</Size ${m}/Root 1 0 R>>\nstartxref\n${x}\n%%EOF`);return new Blob(out,{type:'application/pdf'});
}
const smenu=o=>{$('smenu').hidden=!o;$('save').setAttribute('aria-expanded',o)};
$('save').hidden=false;$('save').onclick=()=>{menu(false);pops();smenu($('smenu').hidden)};$('s0').onclick=()=>smenu(false);
const lname=()=>$('ttl').textContent;
$('s1').onclick=async()=>{smenu(false);give(await toBlob(await pageJpeg(pg()),'image/png'),`${lname()} - صفحة ${G.cur+1}.png`)};
$('s2').onclick=async()=>{smenu(false);note('بيجهّز الملف…');
  try{const used=new Set([...S.values()].map(s=>s.p)),pages=G.l.filter(p=>used.has(p));if(!pages.length)pages.push(pg());
    const j=[];for(const p of pages)j.push(new Uint8Array(await(await toBlob(await pageJpeg(p),'image/jpeg',.9)).arrayBuffer()));
    give(pdfOf(j),lname()+'.pdf');tip(`الملف اتحفظ وفيه ${j.length===1?'صفحة واحدة':j.length===2?'صفحتين':j.length+' صفحات'}.`)}
  catch{note('الملف ما اتحفظش. جرّب تاني.')}};

/* ---------- what is open beside the board, kept with the lesson ---------- */
// The database gets names, links and positions only. For a file on this computer the browser keeps a pointer to it
// (a file handle, in IndexedDB on this device), never a copy; it may ask the person again before opening it.
const HDB=()=>new Promise((ok,no)=>{const q=indexedDB.open('sabora-files',1);q.onupgradeneeded=()=>q.result.createObjectStore('h');q.onsuccess=()=>ok(q.result);q.onerror=()=>no(q.error)});
const hdo=async(m,...a)=>{const db=await HDB();try{return await new Promise((ok,no)=>{const q=db.transaction('h',m==='get'?'readonly':'readwrite').objectStore('h')[m](...a);q.onsuccess=()=>ok(q.result);q.onerror=()=>no(q.error)})}finally{db.close()}};
let filesFor=null,sig='',fsT=0,fsSoon=Infinity,fsBusy=false;
const KINDS=['vid','pdf','html','img','txt','yt','web'];
const pos=d=>d.want||{p:d.p,z:d.z,t:d.yt?d.yt.t|0:d.v?d.v.currentTime|0:0};
const filesNow=()=>({a:Math.max(0,docs.slice(0,act+1).filter(d=>d.k!=='scr').length-1),l:docs.filter(d=>d.k!=='scr').slice(0,40).map(d=>({i:d.id,k:d.k,f:d.f.slice(0,180),...(d.link?{u:d.link.slice(0,1500)}:{}),...pos(d)}))});
const shape=f=>JSON.stringify([f.a,f.l.map(d=>[d.i,d.f,d.p,d.z])]);
// called whenever something about the open files changes: soon for a real change, now and then for a moving video
function noteFiles(){
  if(role!=='lap'||!B||filesFor!==B)return;
  const s=shape(filesNow()),ms=s!==sig?1500:20000,at=Date.now()+ms;
  if(at<fsSoon){fsSoon=at;clearTimeout(fsT);fsT=setTimeout(saveFiles,ms)}
}
async function saveFiles(){
  clearTimeout(fsT);fsSoon=Infinity;if(!B||filesFor!==B||!sb||role!=='lap')return true;
  const b=B,f=filesNow(),l=lessons.find(q=>q.id===b);if(l&&JSON.stringify(l.files||{a:0,l:[]})===JSON.stringify(f)){sig=shape(f);return true}
  const old=l?.files;if(l)l.files=f;
  const{error}=await sb.from('sabora_boards').update({files:f}).eq('id',b).then(r=>r,e=>({error:e}));
  if(error){if(l)l.files=old;fsSoon=Date.now()+8000;fsT=setTimeout(saveFiles,8000);return false}
  if(b===B)sig=shape(f);return true;
}
const closeAll=()=>{while(docs.length)close(docs.length-1)};
async function restore(b,f){
  if(filesFor===b||role!=='lap'||b!==B)return;filesFor=null;const l=Array.isArray(f?.l)?f.l.filter(q=>q&&KINDS.includes(q.k)&&typeof q.f==='string'&&isId(q.i)).slice(0,40):[];
  const mine_=docs.splice(0);                                        // anything opened meanwhile stays, after the saved ones
  for(const q of l){
    const d=addDoc(q.f,q.k);d.id=q.i;d.want={p:int(q.p,1,99999),z:clamp(Number(q.z)||1,.5,4),t:int(q.t,0,864000)};
    if(q.u&&/^https?:\/\//.test(q.u)){d.link=q.u;loadLink(d)}else shut(d);
  }
  docs.push(...mine_);filesFor=b;sig=shape({...filesNow(),a:int(f?.a,0,40)});
  if(docs.length)show(mine_.length?docs.length-1:int(f?.a,0,docs.length-1));
  await openSaved(false);
}
// a saved file that is not open yet: its tab is there, and one press opens all of them
function shut(d,lost){
  d.wait=true;d.lost=!!lost;const box=document.createElement('div'),h=document.createElement('b'),p=document.createElement('p');box.className='shut';h.dir='auto';h.textContent=d.f;
  p.textContent=lost==='gone'?'الملف اتنقل أو اتمسح من مكانه. اختاره من مكانه الجديد.':lost?'الملف ده مش معروف مكانه على الجهاز ده. اختاره مرة واحدة والتطبيق هيفتكره.':'المتصفح محتاج دوسة منك عشان يفتح الملفات من جهازك.';
  box.append(h,p);
  if(!lost)box.append(btn('افتح ملفات الدرس','',()=>openSaved(true)));
  box.append(btn(lost?'اختار الملف':'اختار ملف تاني',lost?'':'lite',()=>replaceFile(d)));
  d.el.className='doc';d.el.replaceChildren(box);
}
let opening=false;
async function openSaved(ask){
  if(opening)return;opening=true;
  try{for(const d of [...docs]){
    if(!d.wait||d.lost)continue;let h=null;try{h=await hdo('get',d.id)}catch{}
    if(!docs.includes(d))continue;
    if(!h?.getFile){shut(d,'unknown');continue}
    try{let ok=await h.queryPermission?.({mode:'read'})??'granted';if(ok!=='granted'&&ask)ok=await h.requestPermission({mode:'read'});if(ok!=='granted')continue;
      const f=await h.getFile();if(docs.includes(d))await fill(d,f)}
    catch(e){if(e?.name==='NotFoundError')shut(d,'gone')}
  }}finally{opening=false}
  share();
}
async function replaceFile(d){
  let h=null,f=null;
  if(window.showOpenFilePicker){try{[h]=await showOpenFilePicker();f=await h.getFile()}catch{return}}
  else{f=await new Promise(ok=>{const q=document.createElement('input');q.type='file';q.onchange=()=>ok(q.files[0]);q.click()});if(!f)return}
  const k=kind(f);if(!k){say(`«${f.name}» بيتفتح ببرنامجه هو. افتحه عادي على اللابتوب وخلّي السبورة جنبه.`);return}
  if(k!==d.k||f.name!==d.f)d.want=null;d.k=k;d.f=f.name;d.byHand=!h;if(h)await hdo('put',h,d.id).catch(()=>{d.byHand=true});
  if(docs.includes(d)){await fill(d,f);show(docs.indexOf(d))}
}
async function fill(d,f){
  d.wait=d.lost=false;d.el.replaceChildren();d.el.className='doc '+d.k;
  try{await OPEN[d.k](d,f)}catch(e){const i=docs.indexOf(d);if(i>=0)close(i);
    say(e?.name==='PasswordException'?`«${d.f}» عليه كلمة سر. افتحه ببرنامجه وخلّي السبورة جنبه.`:`ما قدرتش أفتح «${d.f}». افتحه ببرنامجه وخلّي السبورة جنبه.`);return}
  settle(d);if(docs[act]===d)show(act);
}
// back to the saved page, zoom or second, once the file is on screen
function settle(d){
  const w=d.want;if(!w||d.wait||d.el.hidden||d.yt||d.k==='web')return;
  if(d.k==='pdf'&&!d.pages)return;if(d.k==='vid'&&!(d.v?.readyState>0))return;
  d.want=null;d.z=w.z;d.el.style.setProperty('--z',w.z);
  if(d.v&&w.t)d.v.currentTime=Math.min(w.t,Math.max(0,(d.v.duration||w.t)-1));
  if(d.pages&&w.p>1){d.p=clamp(w.p,1,d.n);requestAnimationFrame(()=>{d.el.scrollTop=d.pages[d.p-1].offsetTop})}
}
async function pickFiles(){
  if(!window.showOpenFilePicker){$('file').click();return}
  let hs;try{hs=await showOpenFilePicker({multiple:true})}catch(e){if(e?.name!=='AbortError')$('file').click();return}
  const fs=[];for(const h of hs)fs.push(await h.getFile());openFiles(fs,hs);
}
$('keepl').onclick=async()=>{
  if(!B)return;$('keepl').disabled=true;note('بيحفظ الدرس…');keep();
  for(let k=0;k<40&&(dirty.size||gDirty||busy);k++){await flush();if(saved==='wait')break;await wait(busy?250:20)}
  const ok=await saveFiles();await Promise.race([sendFiles(),wait(8000)]);$('keepl').disabled=false;
  if(!ok||dirty.size||gDirty||upQ.length){note('الدرس محفوظ على الجهاز ده، ولسه ما وصلش لحسابك. هيتحفظ لوحده لما النت يرجع.');return}
  const l=docs.filter(d=>d.k!=='scr'),n=l.length,hand=l.filter(d=>d.byHand).length,scr=docs.length-n;
  note('الدرس اتحفظ: الكتابة'+(n?` و${n===1?'ملف أو رابط واحد':n===2?'ملفين أو روابط':n+' من الملفات والروابط'}`:'')+'.'+(hand?' الملفات اللي المتصفح ما يعرفش مكانها هتختارها بإيدك المرة الجاية.':'')+(scr?' البرنامج المعروض مش بيتحفظ.':''));
  const t=$('note').textContent;setTimeout(()=>{if($('note').textContent===t)note('')},7000);
};
document.addEventListener('visibilitychange',()=>{if(document.hidden&&B)saveFiles()});

/* ---------- updates ---------- */
const MYV=new URL(document.currentScript?.src||location.href).searchParams.get('v');let newAt=0;
async function checkNew(now){
  if(!MYV||document.hidden||Date.now()-newAt<(now===true?8000:45000))return;newAt=Date.now();
  try{const v=(await(await fetch('version.txt?t='+Date.now(),{cache:'no-store'})).text()).trim();if(/^[0-9a-f]{14}$/.test(v)&&v!==MYV)$('upd').hidden=false}catch{}
}
$('upd').onclick=async()=>{keep();$('upd').disabled=true;await Promise.race([Promise.all([flush(),saveFiles()]),wait(4000)]);location.reload()};
setInterval(checkNew,60000);document.addEventListener('visibilitychange',()=>checkNew(true));addEventListener('focus',()=>checkNew(true));setTimeout(checkNew,4000);

/* ---------- start ---------- */
layout();tray(hideT);fit();ui();
$('float').hidden=!(dpip||document.pictureInPictureEnabled)||/Android|iPhone|iPad/.test(navigator.userAgent);
/* ---------- lessons ---------- */
let lessons=[];
const panel=o=>{$('panel').hidden=!o;$('less').setAttribute('aria-expanded',o);if(o)listLessons()};
$('less').onclick=()=>panel($('panel').hidden);
document.addEventListener('pointerdown',e=>{if(!$('panel').hidden&&!$('panel').contains(e.target)&&!$('less').contains(e.target))panel(false)});
const title=()=>{const t=lessons.find(l=>l.id===B)?.title||'سبورة الشرح';$('ttl').textContent=t;document.title=t==='سبورة الشرح'?t:t+' – سبورة الشرح'};
async function fetchLessons(){const{data,error}=await sb.from('sabora_boards').select('id,title,state,files,updated_at').order('updated_at',{ascending:false}).limit(500);if(error)throw error;lessons=data;
  try{localStorage.setItem(KEY+'-list-'+uid,JSON.stringify(data))}catch{}title();return data}
async function listLessons(){drawLessons();try{await fetchLessons();if(!$('list').querySelector('input'))drawLessons()}catch{}}
function drawLessons(){
  $('list').replaceChildren(...lessons.map(l=>{
    const li=document.createElement('li'),op=btn('','op',()=>{panel(false);if(l.id!==B)openBoard(l.id)}),when=document.createElement('small');
    li.className=l.id===B?'on':'';op.append(l.title,when);when.textContent=new Date(l.updated_at).toLocaleDateString('ar-EG',{day:'numeric',month:'long',hour:'numeric',minute:'2-digit'});
    const del=btn('امسح','sm',async()=>{
      if(!del.classList.contains('red')){del.classList.add('red');del.textContent='امسح نهائي؟';setTimeout(()=>{del.classList.remove('red');del.textContent='امسح'},4000);return}
      const{error}=await sb.from('sabora_boards').delete().eq('id',l.id);if(error){note('الدرس ما اتمسحش. اتأكد من الإنترنت وجرّب تاني.');return}
      try{localStorage.removeItem(lkey(l.id))}catch{}
      for(const f of l.files?.l||[])hdo('delete',f.i).catch(()=>{});
      (async()=>{const dir=uid+'/'+l.id;upQ=upQ.filter(q=>!q.startsWith(dir));upSave();const{data}=await sb.storage.from('sabora').list(dir,{limit:1000});if(data?.length)await sb.storage.from('sabora').remove(data.map(f=>dir+'/'+f.name))})().catch(()=>{});
      lessons=lessons.filter(q=>q!==l);if(l.id===B){filesFor=null;B=null;await openBoard(lessons[0]?.id||await newLesson())}room?.emit('lessons');drawLessons()});
    li.append(op,btn('سمّي','sm',()=>{
      const f=document.createElement('input');f.value=l.title;f.maxLength=120;f.setAttribute('aria-label','اسم الدرس');let done=false;
      const ok=async()=>{if(done)return;done=true;const t=f.value.trim();if(t&&t!==l.title){const{error}=await sb.from('sabora_boards').update({title:t}).eq('id',l.id);if(error)note('الاسم ما اتحفظش. اتأكد من الإنترنت وجرّب تاني.');else{l.title=t;title();room?.emit('lessons')}}drawLessons()};
      f.onkeydown=e=>{if(e.key==='Enter')ok();if(e.key==='Escape'){done=true;drawLessons()}};f.onblur=ok;li.replaceChildren(f,btn('تمام','sm',ok));f.focus();f.select()}),del);
    return li}));
}
async function newLesson(){const{data,error}=await sb.from('sabora_boards').insert({title:'درس '+new Date().toLocaleDateString('ar-EG',{day:'numeric',month:'long'})}).select('id,title,state,files,updated_at').single();if(error)throw error;lessons.unshift(data);return data.id}
$('newl').onclick=async()=>{try{const id=await newLesson();panel(false);openBoard(id)}catch{note('ما قدرتش أعمل درس جديد. اتأكد من الإنترنت وجرّب تاني.')}};
// opening a lesson on one device opens it on the others
async function openBoard(b,quiet){
  if(b===B)return;
  if(B){keep();if(dirty.size||gDirty)await Promise.race([flush(),new Promise(r=>setTimeout(r,2500))])}
  if(filesFor){await Promise.race([saveFiles(),wait(2500)])}clearTimeout(fsT);fsSoon=Infinity;filesFor=null;sig='';closeAll();say('');
  B=b;S=new Map();dead=new Set();dirty=new Set();gDirty=false;hash=0;order=0;G=newG();undoS=[];redoS=[];outQ=[];delQ=[];lives.clear();spots.clear();parts.clear();lists.clear();mine=null;pid=null;diffAt=0;imgs.clear();alias.clear();drag=null;if(typing)closeText(false);free=null;area=painting=cut=null;comp=null;xfOff();choose(null);
  try{const z=JSON.parse(localStorage.getItem(lkey(b)));if(z){z.s.forEach(put);dead=new Set(z.x);G=normG(z.g);dirty=new Set(z.q);gDirty=!!z.gq}}catch{}
  const st=lessons.find(l=>l.id===b)?.state;if(st)gotG(st);
  pref('-last-'+uid,b);fl.key='';title();redraw();redrawTop();present({b,h:hash,g:G,r:role});share();
  if(!quiet)room?.emit('open',{b});if(room)gotPeers(room.peers().map(p=>p));
  let fresh=lessons.find(l=>l.id===b)?.files;
  try{const{data}=await sb.from('sabora_boards').select('state,files').eq('id',b).single();if(data&&b===B){fresh=data.files;gotG(data.state);const l=lessons.find(q=>q.id===b);if(l)l.files=data.files}}catch{}
  if(b!==B)return;restore(b,fresh);
  try{await pull(b);later(50)}catch{saved='wait';link();setTimeout(()=>B===b&&pull(b).then(()=>{saved='ok';later(50);link()},()=>{}),8000)}
}
const isUuid=v=>/^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$/.test(v||'');

/* ---------- account ---------- */
let mode_='in',wake=0;
const gate=o=>{$('gate').hidden=!o;if(o)$('email').focus()};
const gmsg=(t,bad)=>{$('gmsg').textContent=t||'';$('gmsg').hidden=!t;$('gmsg').className=bad?'bad':''};
function setMode(m){mode_=m;gmsg('');
  $('go').textContent={in:'دخول',up:'اعمل الحساب',forgot:'ابعتلي رابط',reset:'احفظ الباسوورد'}[m];
  $('gp').textContent={in:'ادخل بنفس الحساب على اللابتوب والتابلت، وهيتوصلوا لوحدهم.',up:'اختار إيميل وباسوورد، وادخل بيهم بعد كده على كل أجهزتك.',forgot:'اكتب إيميلك وهيوصلك رابط لتغيير الباسوورد.',reset:'اكتب الباسوورد الجديد.'}[m];
  $('sw').textContent=m==='in'?'أول مرة؟ اعمل حساب جديد':'عندي حساب، رجّعني للدخول';$('fg').hidden=m!=='in';$('le').hidden=m==='reset';$('lp').hidden=m==='forgot';
  $('pass').autocomplete=m==='in'?'current-password':'new-password'}
$('sw').onclick=()=>setMode(mode_==='in'?'up':'in');$('fg').onclick=()=>setMode('forgot');
const why=e=>{const c=e?.code||'',m=e?.message||'';
  if(c==='invalid_credentials')return'الإيميل أو الباسوورد غلط. راجعهم، أو اعمل حساب جديد لو دي أول مرة.';
  if(c==='email_not_confirmed')return'لسه ما أكدتش إيميلك. افتح رسالة التأكيد ودوس الرابط، وبعدها ارجع ادخل من هنا.';
  if(c==='user_already_exists'||c==='email_exists')return'الإيميل ده ليه حساب بالفعل. ادخل بيه.';
  if(c==='weak_password')return'الباسوورد ضعيف. اختار واحد أطول وفيه حروف وأرقام.';
  if(c==='email_address_invalid'||c==='validation_failed')return'الإيميل مش مكتوب صح.';
  if(c.includes('rate_limit')||e?.status===429)return'محاولات كتير. استنى شوية وجرّب تاني.';
  if(/fetch|network/i.test(m))return'مفيش اتصال. اتأكد من الإنترنت وجرّب تاني.';
  return'حصلت مشكلة. جرّب تاني بعد شوية.'};
$('gf').onsubmit=async e=>{
  e.preventDefault();const email=$('email').value.trim(),password=$('pass').value,m=mode_;
  if(m!=='reset'&&!/^\S+@\S+\.\S+$/.test(email)){gmsg('اكتب إيميلك صح.',1);return}
  if(m!=='forgot'&&password.length<(m==='in'?1:8)){gmsg(m==='in'?'اكتب الباسوورد.':'الباسوورد لازم يبقى 8 حروف أو أكتر.',1);return}
  $('go').disabled=true;gmsg('');const back=location.origin+location.pathname;
  try{
    if(m==='in'){const{error}=await sb.auth.signInWithPassword({email,password});if(error)throw error}
    else if(m==='up'){const{data,error}=await sb.auth.signUp({email,password,options:{emailRedirectTo:back}});if(error)throw error;
      if(!data.session){setMode('in');gmsg(data.user?.identities?.length===0?'الإيميل ده ليه حساب بالفعل. ادخل بيه.':'الحساب اتعمل. افتح إيميلك ودوس رابط التأكيد، وبعدها ارجع هنا وادخل.')}}
    else if(m==='forgot'){const{error}=await sb.auth.resetPasswordForEmail(email,{redirectTo:back});if(error)throw error;gmsg('لو الإيميل ده ليه حساب، هيوصلك عليه رابط.')}
    else{const{error}=await sb.auth.updateUser({password});if(error)throw error;setMode('in');const{data}=await sb.auth.getSession();enter(data.session)}
    $('pass').value='';
  }catch(x){gmsg(why(x),1)}
  $('go').disabled=false;
};
$('out').onclick=async()=>{keep();await Promise.race([saveFiles(),wait(3000)]);await Promise.race([flush(),new Promise(r=>setTimeout(r,3000))]);
  await Promise.race([sendFiles(),wait(6000)]);
  if(dirty.size||upQ.length){note('فيه كتابة لسه ما اتحفظتش على الحساب. وصّل الإنترنت وجرّب تاني.');return}
  room?.close();await sb.auth.signOut({scope:'local'});try{for(const k of Object.keys(localStorage))if(k.startsWith(KEY+'-'+uid)||k===KEY+'-list-'+uid)localStorage.removeItem(k);await caches.delete(IMGC);indexedDB.deleteDatabase('sabora-files')}catch{}location.reload()};

async function enter(session){
  if(!session){gate(true);return}
  if(uid)return;uid=session.user.id;gate(false);$('who').textContent='داخل بحساب '+(session.user.email||'');
  const r=makeRoom(sb,uid,()=>B);
  const hear=(t,f)=>r.on(t,f);
  hear('ink',gotInk);hear('del',m=>gotDel(m.data?.a));hear('have',gotHave);hear('vid',m=>remote(m.data?.a));hear('page',m=>gotG(m.data));hear('say',m=>{if(m.data?.k==='snap')tip('المواقع ويوتيوب لازم أول لقطة ليهم تتاخد من اللابتوب. بعدها هتشتغل من هنا.')});hear('clip',m=>setClip(m.data||{}));hear('scrap',m=>{if(isId(m.data?.i)){lives.delete(m.data.i);redrawTop()}});hear('live',m=>{gotLive(m.data);redrawTop()});
  hear('open',m=>{if(isUuid(m.data?.b)&&m.data.b!==B)(async()=>{if(!lessons.some(l=>l.id===m.data.b))await fetchLessons().catch(()=>{});if(lessons.some(l=>l.id===m.data.b))openBoard(m.data.b,true)})()});
  hear('lessons',()=>fetchLessons().then(()=>{if(!$('panel').hidden)drawLessons();if(B&&!lessons.some(l=>l.id===B)){B=null;const n=room.peers().map(p=>p.presence.b).find(b=>lessons.some(l=>l.id===b))||lessons[0]?.id;if(n)openBoard(n,true)}}).catch(()=>{}));
  room=r;present({r:role,ver:VER,v_:MYV});beHidden();
  try{upQ=JSON.parse(localStorage.getItem(KEY+'-up-'+uid))||[]}catch{}sendFiles();
  const up=new Promise(ok=>{r.onConn(v=>{link();if(v)ok()});setTimeout(ok,2500)});
  try{await fetchLessons()}catch{try{lessons=JSON.parse(localStorage.getItem(KEY+'-list-'+uid))||[]}catch{lessons=[]}}
  await up;await new Promise(ok=>setTimeout(ok,700));   // a moment to hear which lesson the other device has open
  const there=r.peers().map(p=>p.presence.b).find(b=>lessons.some(l=>l.id===b)),last=pref('-last-'+uid);
  try{await openBoard(there||(lessons.some(l=>l.id===last)?last:lessons[0]?.id)||await newLesson(),true)}catch{note('ما قدرتش أفتح الدرس. اتأكد من الإنترنت وافتح الصفحة تاني.')}
  r.onPeers(gotPeers);link();
}
addEventListener('online',()=>{link();later(200);sendFiles()});addEventListener('offline',link);
addEventListener('pagehide',keep);
document.addEventListener('visibilitychange',()=>{if(document.hidden){keep();flush()}else if(B&&Date.now()-wake>60000){wake=Date.now();pull(B).catch(()=>{})}});
(async()=>{
  if('serviceWorker'in navigator&&location.protocol==='https:')navigator.serviceWorker.register('sw.js').catch(()=>{});
  sb=supabase.createClient(SABORA.url,SABORA.key,{realtime:{worker:true,params:{eventsPerSecond:40}},auth:{storageKey:'sabora-auth'}});
  let first=true;
  sb.auth.onAuthStateChange((ev,ses)=>setTimeout(()=>{
    if(ev==='PASSWORD_RECOVERY'){first=false;gate(true);setMode('reset');return}
    if(ev==='SIGNED_OUT'&&uid){location.reload();return}
    if(mode_==='reset')return;
    if(ses)enter(ses);else if(first){gate(true)}first=false},0));
})();
})();
