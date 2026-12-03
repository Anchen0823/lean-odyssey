async page => {
  const root = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/)[0];
  const context = await page.context().browser().newContext({ viewport: { width: 1360, height: 820 } });
  const tab = await context.newPage();
  const view = tab.getByRole("region", { name: "世界地图" });
  const reset = tab.getByRole("button", { name: "恢复原始比例并定位世界" });
  const results = [];
  function check(ok, message) { if (!ok) throw new Error(message); results.push(message); }
  try {
    await tab.goto(root + "?lang=zh");
    await reset.waitFor({ timeout: 120000 });
    await view.evaluate(v => v.scrollTo(v.scrollWidth / 3, v.scrollHeight / 3));
    const box = await view.boundingBox();
    const x = box.x + box.width * .4, y = box.y + box.height * .45;
    const sample = () => view.evaluate((v, p) => {
      const svg = v.querySelector("svg");
      const point = new DOMPoint(p.x, p.y).matrixTransform(svg.getScreenCTM().inverse());
      return { x: point.x, y: point.y, width: svg.getBoundingClientRect().width, left: v.scrollLeft, top: v.scrollTop };
    }, { x, y });
    const original = await sample();
    await tab.mouse.move(x, y);
    await tab.mouse.wheel(0, -150);
    await tab.waitForFunction(width => document.querySelector('[aria-label="世界地图"] svg').getBoundingClientRect().width > width + 10, original.width);
    const larger = await sample();
    check(Math.hypot(larger.x - original.x, larger.y - original.y) < 3, "Wheel zoom preserves the map point under the mouse");
    await tab.mouse.wheel(0, 150);
    await tab.waitForFunction(width => Math.abs(document.querySelector('[aria-label="世界地图"] svg').getBoundingClientRect().width - width) < 2, original.width);
    const before = await sample();
    await tab.mouse.down();
    await tab.mouse.move(x + 100, y - 80, { steps: 8 });
    await tab.mouse.up();
    const after = await sample();
    check(Math.abs(after.left - before.left + 100) < 2 && Math.abs(after.top - before.top - 80) < 2, "Left drag pans on both axes");
    await tab.getByRole("button", { name: "放大地图" }).click();
    await reset.click();
    check(Math.abs((await sample()).width - original.width) < 2, "Reset restores the original zoom");
    const node = view.locator("a circle").first();
    await node.scrollIntoViewIfNeeded();
    const icon = await node.boundingBox();
    const nx = icon.x + icon.width / 2, ny = icon.y + icon.height / 2;
    const href = await node.evaluate(c => c.closest("a").getAttribute("href"));
    await tab.mouse.move(nx, ny);
    await tab.mouse.down();
    await tab.mouse.move(nx + 36, ny + 22, { steps: 5 });
    await tab.mouse.up();
    check(await view.isVisible() && tab.url().split("?")[0] === root, "Dragging a playable node keeps the map open");
    await node.click();
    await tab.waitForURL(url => url.pathname === href);
    check(!await reset.isVisible(), "A normal click still opens the world or level");
    return results;
  } finally { await context.close(); }
}
