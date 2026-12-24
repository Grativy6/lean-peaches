"""Run with python test_ui.py after installing Playwright and its Chromium.
Set CHROMIUM to an existing executable to use that browser instead.
"""
import os
from pathlib import Path

from playwright.sync_api import sync_playwright


def check_ui(page):
    page.set_default_timeout(3000)
    page.goto(Path(__file__).with_name("index.html").resolve().as_uri())
    read = page.text_content
    click = page.click
    assert read("#interval") == "0–4"
    for size in (1100, 390, 320):
        page.set_viewport_size({"width": size, "height": 900})
        page.wait_for_function("""() => document.body.scrollWidth <= innerWidth &&
            document.querySelector('#viewport').scrollWidth <=
            document.querySelector('#viewport').clientWidth""")
    click("#binaryDetail summary")
    assert page.locator("#cells .ask,#cells .yes").count() == 6
    click("#binaryDetail summary")
    click("#show")
    assert not read("#matching")
    click("#k4")
    assert read("#example").startswith("4 of 5")
    click("#event0")
    click("#event1")
    assert read("#interval") == "1–4"
    click("#reset")
    click("#audit")
    assert not read("#matching")
    click(".event.mark")
    assert read("#interval") == "1–3"
    click("#undo")
    assert read("#interval") == "0–4"
    click("#hard")
    for upper in (3, 2, 1, 0):
        click("#next")
        assert read("#interval") == (f"0–{upper}" if upper else "0")
    assert page.is_disabled("#next")
    click("#audit")
    click("#group")
    assert read("#interval") == "0"
    click("#reverse")
    assert read("#interval") == "5"
    for _ in range(5):
        click("#less")
    assert page.is_disabled("#less") and read("#interval") == "0"
    click("#more")
    assert read("#interval") == "0"


def check_examples(page):
    # Exercise the board's actual code for every balanced log through eight pairs.
    return page.evaluate("""() => {
        let examples = 0, checks = 0;
        for (let n = 0; n <= 8; n++) {
            for (let i = 0; i < 2 ** (2*n); i++) {
                log = n ? i.toString(2).padStart(2*n,'0')
                    .replaceAll('1','E').replaceAll('0','P') : '';
                if (log.split('E').length !== n+1) continue;
                const B = bounds(log);
                const grid = cellPlan(), sz = n;
                let minimum = Infinity;
                for(let c=0; c<Math.max(1,sz); c++){
                    let cost=0;
                    for(const p of positions('P')){
                        const x=Math.abs(positions('E').filter(e=>e<p).length-c);
                        cost+=Math.min(x,sz-x);
                    }
                    minimum=Math.min(minimum,cost);
                }
                if(grid.cost!==minimum)throw Error('Bad cell plan '+log);
                for (k = B.l; k <= B.u; k++) {
                    audited = [];
                    let r = state();
                    if (r.L.filter(({p,e}) => p < e).length !== k ||
                        new Set(r.L.map(x => x.e)).size !== n ||
                        r.marked.length !== B.w) throw Error('Bad pairing ' + log + ' ' + k);
                    examples++;
                    while (r.next.length) {
                        audited.push(r.next[0]);
                        r = state();
                        if (r.width > r.next.length || r.l > k || r.u < k ||
                            (k === B.l && r.width !== B.w - audited.length))
                            throw Error('Bad audit ' + log + ' ' + k + ' ' + audited);
                        checks++;
                    }
                }
            }
        }
        return [examples, checks];
    }""")


if __name__ == "__main__":
    with sync_playwright() as driver:
        browser = driver.chromium.launch(executable_path=os.getenv("CHROMIUM"))
        page = browser.new_page()
        errors = []
        page.on("pageerror", lambda error: errors.append(error))
        check_ui(page)
        examples, checks = check_examples(page)
        assert (examples, checks) == (81915, 290920)
        assert not errors, errors
        print(f"Passed UI checks, {examples:,} examples and {checks:,} audit steps")
        browser.close()
