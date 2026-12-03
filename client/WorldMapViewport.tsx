import { type PointerEvent, type ReactNode, type RefObject, useEffect, useRef, useState } from 'react'
import { useTranslation } from 'react-i18next'

type Props = {
  ref: RefObject<HTMLDivElement | null>
  className: string
  children: ReactNode
}

/** Resize the original drawing so native scrollbars and link hit areas stay in sync. */
function zoom(view: HTMLElement, factor: number, x: number, y: number) {
  const svg = view.querySelector('svg')!
  const before = svg.getBoundingClientRect()
  const width = svg.width.baseVal.value
  const fitWidth = Math.min(width, view.clientWidth, view.clientHeight * before.width / before.height)
  const next = Math.max(fitWidth, Math.min(width * 4, before.width * factor))
  const relX = (x - before.left) / before.width
  const relY = (y - before.top) / before.height
  svg.style.width = next + 'px'
  const after = svg.getBoundingClientRect()
  view.scrollLeft += after.left + relX * after.width - x
  view.scrollTop += after.top + relY * after.height - y
  return Math.round(100 * next / width)
}

export function WorldMapViewport({ ref, className, children }: Props) {
  const { i18n } = useTranslation()
  const zh = i18n.language.startsWith('zh')
  const [percent, setPercent] = useState(100)
  const pointer = useRef<{id: number, x: number, y: number, left: number, top: number} | null>(null)
  const dragged = useRef(false)

  useEffect(() => {
    const view = ref.current!
    function wheel(event: WheelEvent) {
      if (!event.deltaY || event.shiftKey) return
      event.preventDefault()
      const unit = event.deltaMode === 1 ? 16 : event.deltaMode === 2 ? view.clientHeight : 1
      const delta = Math.max(-400, Math.min(400, event.deltaY * unit))
      setPercent(zoom(view, Math.exp(-delta * 0.002), event.clientX, event.clientY))
    }
    view.addEventListener('wheel', wheel, { passive: false })
    return () => view.removeEventListener('wheel', wheel)
  }, [ref])

  function start(event: PointerEvent<HTMLDivElement>) {
    if (event.pointerType !== 'mouse' || event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return
    const view = event.currentTarget
    const bounds = view.getBoundingClientRect()
    if (event.clientX - bounds.left >= view.clientWidth || event.clientY - bounds.top >= view.clientHeight) return
    dragged.current = false
    pointer.current = { id: event.pointerId, x: event.clientX, y: event.clientY, left: view.scrollLeft, top: view.scrollTop }
    // Capture on the pressed element so a stationary click still reaches its original link.
    if (event.target instanceof Element) event.target.setPointerCapture(event.pointerId)
  }

  function move(event: PointerEvent<HTMLDivElement>) {
    const start = pointer.current
    if (!start || start.id !== event.pointerId) return
    const dx = event.clientX - start.x
    const dy = event.clientY - start.y
    if (!dragged.current && Math.hypot(dx, dy) < 5) return
    dragged.current = true
    event.currentTarget.dataset.dragging = 'true'
    event.currentTarget.scrollTo(start.left - dx, start.top - dy)
  }

  function end(event: PointerEvent<HTMLDivElement>) {
    if (pointer.current?.id !== event.pointerId) return
    pointer.current = null
    delete event.currentTarget.dataset.dragging
  }

  function zoomAtCenter(factor: number) {
    const view = ref.current!
    const box = view.getBoundingClientRect()
    setPercent(zoom(view, factor, box.left + view.clientWidth / 2, box.top + view.clientHeight / 2))
  }

  function reset() {
    const view = ref.current!
    view.querySelector('svg')!.style.removeProperty('width')
    setPercent(100)
    const world = view.querySelector('[data-playable]') ?? view.querySelector('svg circle')
    world?.scrollIntoView({ block: 'center', inline: 'center' })
  }

  const resetLabel = zh ? '恢复原始比例并定位世界' : 'Reset zoom and locate world'
  return (
    <div className="relative h-full">
      <div ref={ref} role="region" aria-label={zh ? '世界地图' : 'World map'} tabIndex={0}
        className={className + ' overscroll-contain cursor-grab [&>svg]:cursor-grab data-[dragging=true]:cursor-grabbing data-[dragging=true]:[&_*]:cursor-grabbing!'}
        onPointerDown={start} onPointerMove={move} onPointerUp={end} onPointerCancel={end} onLostPointerCapture={end}
        onDragStart={event => { if (pointer.current) event.preventDefault() }}
        onClickCapture={event => {
          if (event.detail && dragged.current) {
            event.preventDefault()
            event.stopPropagation()
            dragged.current = false
          }
        }}>
        {children}
      </div>
      <div role="group" aria-label={zh ? '地图缩放' : 'Map zoom'}
        className="absolute top-2 right-5 flex items-center divide-x divide-gray-300 overflow-hidden rounded-md border border-gray-300 bg-white text-sm text-gray-800 shadow-sm [&>button]:cursor-pointer [&>button]:px-2 [&>button]:py-1 [&>button:hover]:bg-gray-100 [&>button:focus-visible]:outline-inset">
        <button type="button" aria-label={zh ? '缩小地图' : 'Zoom out'} onClick={() => zoomAtCenter(1 / 1.25)}>−</button>
        <button type="button" title={resetLabel} aria-label={resetLabel} onClick={reset}>{percent}%</button>
        <button type="button" aria-label={zh ? '放大地图' : 'Zoom in'} onClick={() => zoomAtCenter(1.25)}>+</button>
      </div>
    </div>
  )
}
