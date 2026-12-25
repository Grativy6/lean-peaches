"""Run python test_ui.py with Playwright >= 1.45 and its Chromium installed.
Set CHROMIUM to use an existing browser executable instead.
"""
import os
from pathlib import Path

from playwright.sync_api import sync_playwright


def numbers(page, selector):
    return [int(v) for v in page.locator(selector).all_text_contents()]


def check_width(page):
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth"), page.url


def check_meter(page):
    click = page.click
    assert page.locator(".tile.hit").count() == 16
    page.press("#gamma", "ArrowLeft")
    assert page.text_content("#reading") == "1 m"
    assert page.is_visible("#tile15.unique")  # A singleton despite zero bits.
    page.press("#floor", "ArrowLeft")
    assert page.locator(".tile.hit").count() == 15
    click("#g1")
    assert page.is_disabled("#pass") and page.is_visible("#tile14.unique")
    click("#g8")
    click("#tile15")
    click("#b2")
    assert numbers(page, ".tile.hit strong") == [11, 15]
    click("#enough")
    assert page.is_visible("#b3[aria-pressed=true]")
    assert page.text_content("#tile15.unique span:last-child") == "111"
    click("#pass")
    page.clock.fast_forward(500)
    assert page.get_attribute("#cabin", "transform")
    click("#pass")
    assert page.get_attribute("#cabin", "transform") is None
    click("#pass")
    page.clock.fast_forward(4000)
    assert page.get_attribute("#cabin", "transform") is None
    assert page.is_visible("#tile15.unique")


def sweep_meter(page):
    # Compare the displayed tiles to equality of the reading and sent bits.
    checked = page.evaluate("""() => {
        let checked = 0;
        for (let g = 1; g <= 16; g++) {
            el('gamma').value = g;
            for (let b = 0; b <= 4; b++) {
                el('b' + b).click();
                let unique = true;
                for (let k = 0; k < 16; k++) {
                    el('tile' + k).click();
                    const actual = [...document.querySelectorAll('.hit strong,.unique strong')]
                        .map(e => Number(e.textContent));
                    const expected = marks.filter(j =>
                        Math.floor(j/g) === Math.floor(k/g) && (j-k) % (2**b) === 0);
                    if (String(actual) !== String(expected))
                        throw Error('Wrong candidates for gamma, bits, floor ' + [g,b,k]);
                    unique &&= actual.length === 1;
                    checked++;
                }
                if (unique !== (2**b >= g)) throw Error('Wrong bit threshold ' + [g,b]);
            }
        }
        return checked;
    }""")
    assert checked == 1280
    print(f"  {checked:,} meter settings")


def check_shadow(page):
    click = page.click
    for mode in ("fixed", "phase"):
        click(f"[data-mode={mode}]")
        assert numbers(page, ".mark.win") == [11]
        click("#mix")
        assert page.is_hidden("#times")
        assert numbers(page, ".mark.win") == [11]
        click("#first")
        assert page.is_disabled("#mix") and page.is_visible("#times")
        assert page.locator(".mark.good").count() == 16
        click("#step")
        assert page.locator("#tape .wait").count() == 15
        click("#end")
        assert page.is_disabled("#step") and numbers(page, ".mark.win") == [11]
        click("#edge")
        if mode == "fixed":
            assert page.is_disabled("#mix") and page.locator(".mark.good").count() == 16
            assert numbers(page, "#tape .cell") == list(range(16))
            click("#edge")
        else:
            assert page.is_hidden("#ref")
            first = numbers(page, "#tape .cell")
            assert numbers(page, ".mark.good") == list(range(14))
            click("#edge")
            assert numbers(page, "#tape .cell") == first
            page.check("#basechoice")
            assert numbers(page, ".mark.win") == [6]
            page.press("#phase", "End")
            page.press("#mark", "End")
            page.uncheck("#basechoice")
            assert numbers(page, ".mark.win") == [15]  # Only 15 + 15 can sum to 30.
        check_width(page)

    click("[data-mode=adaptive]")
    click("#edge")
    page.clock.fast_forward(7000)
    assert numbers(page, "#cuts td:first-child") == [8, 20, 34, 49]
    assert numbers(page, ".mark.win") == [15]
    click("#random")
    assert page.is_hidden("#mark")
    click("#play")
    page.clock.fast_forward(1200)
    click("#play")
    assert page.locator(".mark.good").count() == 8
    click("#end")
    recovered = numbers(page, ".mark.win")
    click("#reveal")
    assert recovered == [int(page.input_value("#mark"))]


def sweep_shadow(page):
    counts = page.evaluate("""() => {
        let phases = 0, subsets = 0;
        for (const mark of I) {
            i = mark;
            mode = 'fixed'; alias = false; mixed = false;
            const trace = samples();
            if (sum(trace.map(r => r.v)) !== i || String(candidates(trace.slice(1))) !== String(i))
                throw Error('Bad fixed trace ' + i);
            alias = true;
            if (candidates(samples()).length !== 16) throw Error('Bad full-meter trace ' + i);
            mode = 'adaptive'; alias = false;
            const path = samples();
            if (path.length !== 4 || parseInt(path.map(r => r.yes).join(''), 2) !== i)
                throw Error('Bad adaptive bits ' + i);
            path.forEach((r,k) => {
                const left = candidates(path.slice(0,k+1));
                if (r.t <= (path[k-1]?.t ?? 0) || r.t > 49 ||
                    left.length !== 8 >> k || !left.includes(i))
                    throw Error('Bad adaptive step ' + [i,k]);
            });
            mode = 'phase';
            for (const p of I) {
                phase = p;
                const rows = samples();
                ids = shuffle(I); refs = shuffle(I);
                for (mixed of [false,true]) {
                    baseSeen = true;
                    if (String(candidates(rows)) !== String(i)) throw Error('Bad recovery ' + [i,p]);
                    baseSeen = false;
                    const expected = I.filter(j => 0 <= i+p-j && i+p-j < 16);
                    if (String(candidates(rows)) !== String(expected))
                        throw Error('Bad hidden-base candidates ' + [i,p]);
                }
                phases++;
            }
        }
        // Each selected nonzero tick must introduce one new split.
        for (let mask = 0; mask < 2**15; mask++) {
            const ticks = I.filter(t => t && (mask & (1 << (t-1))));
            const traces = new Set(I.map(j => ticks.map(t => meter(j,t)).join(',')));
            if (traces.size !== 1 + ticks.length) throw Error('Bad fixed subset ' + mask);
            subsets++;
        }
        return [phases, subsets];
    }""")
    assert counts == [256, 32768]
    print(f"  16 adaptive paths, {counts[0]} floor/offset pairs, {counts[1]:,} tick subsets")


def check_stride(page):
    click = page.click
    assert numbers(page, "#floors .f") == [11]
    assert sum(numbers(page, "#raw tr:nth-child(3) td")) == 26
    assert sum(numbers(page, "#raw tr:nth-child(4) td")) == 15
    wheel = page.get_attribute("#wheel", "aria-label")
    click("#play")
    page.clock.run_for(350)
    assert page.get_attribute("#wheel", "aria-label") != wheel
    click("#play")
    assert page.get_attribute("#wheel", "aria-label") == wheel
    click("#jump")
    assert numbers(page, "#floors .y") == [9, 10, 11]
    click("#example")
    assert numbers(page, "#floors .y") == [8, 9, 10, 11]
    click("#start1")
    page.press("#floor", "Home")
    assert numbers(page, "#phases .f") == [0, 1, 4, 5, 8, 9, 12, 13]
    click("#add")
    assert page.is_disabled("#add") and page.locator("#phases .f").count() == 16
    click("#clear")
    assert numbers(page, "#phases .f") == [0, 4, 8, 12]
    click("#p16")
    click("#start0")
    assert page.locator("#phases .f").count() == 0
    click("#add")
    assert numbers(page, "#phases .f") == list(range(1, 16))
    assert page.is_disabled("#add")  # Position zero never separates floors.
    page.press("#stride", "End")
    page.press("#size", "End")
    page.press("#floor", "End")
    assert numbers(page, "#floors .y") == list(range(16, 24))
    page.press("#size", "Home")
    assert page.input_value("#floor") == "1"
    assert numbers(page, "#floors .y") == [0, 1]
    click("#reset")
    assert numbers(page, "#floors .f") == [11] and page.is_disabled("#add")


def sweep_stride(page):
    # Enumerate actual matching traces independently of the gcd decoder.
    counts = page.evaluate("""() => {
        let floors = 0, schedules = 0;
        for (let n = 2; n <= 24; n++) for (let h = 1; h <= 32; h++) {
            const z = values(n,h,0), marks = range(n);
            if (new Set(z.pos).size !== z.m || (z.m*h)%n !== 0)
                throw Error('Bad orbit ' + [n,h]);
            for (const k of marks) {
                const data = values(n,h,k);
                const matches = marks.filter(j =>
                    data.times.every((t,u) => Math.floor((j+t)/n) === data.floor[u]));
                if (matches.length !== z.d || data.lo !== matches[0] ||
                    data.hi !== matches.at(-1) || data.rank !== Math.floor(k/z.d))
                    throw Error('Bad stride decoder ' + [n,h,k]);
                floors++;
            }
            if (z.d > 12) continue;
            for (let mask = 0; mask < 2**z.d; mask++) {
                const active = range(z.d).filter(j => mask & (1 << j));
                const view = coverage(n,h,active);
                const traces = new Set(marks.map(j =>
                    view.times.map(t => Math.floor((j+t)/n)).join(',')));
                if (traces.size !== n-view.missing.length)
                    throw Error('Bad start schedule ' + [n,h,mask]);
                schedules++;
            }
        }
        return [floors, schedules];
    }""")
    assert counts == [9568, 33350]
    print(f"  {counts[0]:,} stride settings, {counts[1]:,} start schedules (gcd <= 12)")


if __name__ == "__main__":
    with sync_playwright() as driver:
        browser = driver.chromium.launch(executable_path=os.getenv("CHROMIUM"))
        for width, height in ((1280, 960), (390, 844)):
            page = browser.new_page(viewport={"width": width, "height": height},
                                    is_mobile=width == 390, has_touch=width == 390)
            page.set_default_timeout(4000)
            errors = []
            page.on("pageerror", lambda error: errors.append(str(error)))
            page.clock.install()
            page.clock.pause_at(page.evaluate("Date.now()") / 1000 + 60)
            for name, check, sweep in (
                ("The-Last-Meter.html", check_meter, sweep_meter),
                ("The-Moving-Shadow.html", check_shadow, sweep_shadow),
                ("Every-Third-Tick.html", check_stride, sweep_stride),
            ):
                page.goto(Path(__file__).with_name(name).resolve().as_uri())
                check_width(page)
                check(page)
                check_width(page)
                assert not errors, errors
                print(f"{name} at {width}×{height} passed")
                if width == 1280:
                    sweep(page)
                    assert not errors, errors
            page.close()
        browser.close()
