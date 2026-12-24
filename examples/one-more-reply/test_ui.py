"""Optional offline browser checks. Use Python Playwright and Chromium."""
from pathlib import Path
import os
import tempfile
from playwright.sync_api import sync_playwright

ROOT=Path(__file__).resolve().parent
with sync_playwright() as pw, tempfile.TemporaryDirectory() as tmp:
    opts = {"executable_path":os.environ["CHROMIUM"]} if "CHROMIUM" in os.environ else {}
    browser=pw.chromium.launch(**opts)
    page=browser.new_page(viewport={"width":1200,"height":980},offline=True)
    page.set_default_timeout(4000)
    errors=[]
    page.on("pageerror",lambda err:errors.append(str(err)))
    page.goto((ROOT/"index.html").as_uri())
    value=lambda k:page.locator("#"+k).text_content()
    checked=0
    for k in range(7):
        for twice in (False,True):
            for upper in (False,True):
                page.locator("#extra").fill(str(k))
                page.locator("#double").set_checked(twice)
                page.click("#caseB" if upper else "#caseA")
                n=3+k
                start=([6,3]+[4]*k+[1,6] if upper else
                       [6,1]+[4]*k+([3,6] if twice else [6,3]))
                final=start.copy()
                if twice or upper:
                    final[-2],final[-1]=final[-1],final[-2]
                if twice or not upper:
                    final[0],final[1]=final[1],final[0]
                assert value("clock")==f"1 → {n}"
                assert value("score")==("2 → 3" if upper else "2 → 1")
                for row,order in enumerate([start,final]):
                    strip=page.locator(".strip").nth(row)
                    vals=strip.locator(".gain").all_text_contents()
                    assert [int(x) for x in vals[1:]]==order
                    net=[sum(order[:j])-4*j for j in range(len(order)+1)]
                    got=[int(x.replace("−","-")) for x in strip.locator(".sum").all_text_contents()]
                    assert net==got
                    winner=net.index(max(net))
                    assert net.count(max(net))==1 and winner==(n if row else 1)
                    assert strip.locator(".opt").get_attribute("data-id")==f"{row}-{winner}"
                    for j in range(n+2):
                        inspected=page.evaluate("""([row,j])=>{
                            const node=document.querySelector('[data-id="'+row+'-'+j+'"]');
                            node.click();return document.querySelector('#inspect').textContent;
                        }""",[row,j])
                        if max(net[j:])>net[j]:
                            assert f"adds {max(net[j:])-net[j]} more" in inspected
                        elif j==winner:
                            assert "unique" in inspected
                        else:
                            assert "past the best" in inspected
                        checked+=1
    for width in (320,360,390,640,768,960,1200):
        page.set_viewport_size({"width":width,"height":950})
        for tab in ("game","notes","crowd"):
            page.click("[data-page="+tab+"]")
            assert page.evaluate("document.documentElement.scrollWidth<=innerWidth"),(width,tab)
    page.click("#clear")
    assert value("totals")=="Total2 → 35 → 2"
    assert "3 = 1 + 2" in value("account")
    page.click("#more")
    page.select_option("[data-reader='2']","7")
    assert value("totals")=="Total3 → 611 → 6"
    for i in range(1,6):
        for j in range(i+1,7):
            page.locator("#d").fill(str(i)); page.locator("#e").fill(str(j))
            nt=lambda t:sum(t for v in (2,5,7) if v>t)
            val=lambda t:sum(max(0,v-t) for v in (2,5,7))
            assert value("totals")==f"Total{nt(i)} → {nt(j)}{val(i)} → {val(j)}"
    page.click("[data-page=game]");page.click("#reset")
    assert value("clock")=="1 → 3" and value("score")=="2 → 1"
    with page.expect_download() as item:
        page.click("#download")
    path=Path(tmp)/"proof.lean"
    item.value.save_as(path)
    assert path.read_bytes()==(ROOT/"OneMoreReply.lean").read_bytes()
    assert page.locator('footer a').first.get_attribute("href")=="../../peachedex/index.html#peach/153"
    assert not errors,errors
    browser.close()
    print(f"28 swap experiments, {checked} exit selections, seven screen widths, crowd controls, and byte-identical Lean download passed.")
