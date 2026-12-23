'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'copies.html'),file=path.join(root,'repeat-check.json')
const saved=JSON.parse(fs.readFileSync(file))
for(const [key,h] of Object.entries(saved.sha256))assert.equal(sha(path.resolve(root,'../..',key)),h)
const widths=[320,340,390,430,431,525,620,621,720,820,830,831,960,1152]
const fmt=k=>k.toLocaleString('en-US')
const title=z=>fmt(z[0]-z[1])+' of '+fmt(z[0])+' roots'
const text=z=>z[1]?'Pair lost at address '+fmt(z[4][0][0])+', depth '+z[4][0][1]+'.':'Every place is filled.'
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try {
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  let total=0
  for(const [j,record] of saved.blocks.entries()){
    const displayed=await page.evaluate(index=>{
      $(index?'small':'large').click()
      const table=[]
      for(let m=0;m<18;m++){
        const b=$('exp').children[m]
        b.click()
        if(b.getAttribute('aria-pressed')!=='true'||exp!==m)throw Error('wrong selection')
        const picked=chosen,values=[]
        for(let i=0;i<$('a').children.length;i++){
          $('b').children[i].click()
          if(+$('index').value!==i)throw Error('range')
          values.push(['original','after'].map((id,j)=>{
            const el=$(j?'b':'a').children[i]
            if(el.getAttribute('aria-pressed')!=='true')throw Error('position')
            return [el.className,$(id).querySelector('strong').textContent,$(id).querySelector('p').textContent]
          }))
        }
        const rotated=[]
        if(!$('find').hidden)for(let i=0;i<Number(b.lastChild.textContent)+1;i++){
          $('find').click();rotated.push(chosen)
        }
        table.push([b.lastChild.textContent,picked,rotated,values,$('bRange').textContent,$('result').textContent])
      }
      return table
    },j)
    const matches=[]
    for(const [m,row] of record.shifts.entries()){
      const [digit,idx,rotated,values,range,result]=displayed[m]
      const changes=row.changed.map(k=>k-record.start)
      if(!changes.length)matches.push(m)
      assert.equal(digit,String(changes.length||'✓'))
      assert.equal(idx,changes[0]??(j?32:31))
      if(changes.length)assert.deepEqual(rotated,[...changes,changes[0]])
      else assert.deepEqual(rotated,[])
      assert.equal(range,fmt(record.start+2**m)+' – '+fmt(record.stop+2**m))
      assert.equal(result,changes.length?(changes.length+(changes.length===1?' position changes':' positions change')):'All '+row.values.length+' positions match')
      assert.equal(values.length,row.values.length)
      for(const [i,item] of values.entries()){
        const pair=[record.base[i],row.values[i]]
        assert.equal(pair[1][0]-pair[0][0],2**m)
        for(const z of pair)assert(z[1]===0||z[1]===2&&z[4].length===1)
        assert.deepEqual(item,pair.map(z=>[z[1]?'loss':'full',title(z),text(z)]))
        total++
      }
    }
    assert.deepEqual(matches,j?[10,11,12,13,14,15,16,17]:[16,17])
  }
  assert.equal(total,saved.translations)
  await page.click('#large');await page.click('#record')
  assert.equal(await page.inputValue('#index'),'31')
  await page.press('#index','ArrowRight');assert.equal(await page.inputValue('#index'),'32')
  await page.press('#a button[aria-pressed="true"]','ArrowLeft')
  assert.equal(await page.inputValue('#index'),'31')
  await page.click('#prev');assert.equal(await page.inputValue('#index'),'30')
  await page.click('#next');assert.equal(await page.inputValue('#index'),'31')
  await page.click('#wall');assert.equal(await page.textContent('#result'),'All 44 positions match')
  for(const width of widths){
    await page.setViewportSize({width,height:820})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const group of ['large','small']){
        $(group).click()
        for(const i of [0,5,7,13,16]){
          $('exp').children[i].click()
          for(const el of document.querySelectorAll('body,main,section,details,.group,article,.strip,nav,.row,.labels,#exp,#exp button,footer')){
            if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([group,i,el.id,el.tagName,el.className])
          }
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        $(w===820?'small':'large').click()
        $(w===340?'wall':'record').click()
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+total+' paired counts and loss addresses, 36 shifts, change navigation, keyboard and range, '+widths.length+' widths, offline.')
  const files=[html,__filename,file,path.join(__dirname,'repeat_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
