// node run.mjs name width height object…: draw the objects with the card, and compare with name.ppm. An object is the name of
// its files ".wgsl" and ".values". If there is a file name.clicks, the number of the object seen at each pixel is compared too.
import { create, globals } from 'webgpu'
import fs from 'fs'
Object.assign(globalThis, globals)

const [name, w, h, ...objects] = process.argv.slice(2).map((s, i) => i == 1 || i == 2 ? +s : s)
const gpu = create([])
const adapter = await gpu.requestAdapter()
if (!adapter) { console.log('no card'); process.exit(2) }
const device = await adapter.requestDevice()

const target = (format) => device.createTexture({ size: [w, h], format, usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC })
const color = target('rgba8unorm'), numbers = target('r32uint'), depth = target('depth32float')
const encoder = device.createCommandEncoder()
const attachment = (t) => ({ view: t.createView(), loadOp: 'clear', storeOp: 'store' })
const pass = encoder.beginRenderPass({ colorAttachments: [attachment(color), attachment(numbers)]
  , depthStencilAttachment: { view: depth.createView(), depthLoadOp: 'clear', depthStoreOp: 'store', depthClearValue: 1 } })
for (const [i, o] of objects.entries()) {
  const module = device.createShaderModule({ code: fs.readFileSync(o + '.wgsl', 'utf8') })
  const { messages } = await module.getCompilationInfo()
  for (const m of messages) console.log(o, m.type, m.lineNum, m.message)
  if (messages.length) process.exit(1)
  const pipeline = device.createRenderPipeline({ layout: 'auto', vertex: { module }
    , fragment: { module, targets: [{ format: 'rgba8unorm' }, { format: 'r32uint' }] }
    , depthStencil: { format: 'depth32float', depthWriteEnabled: true, depthCompare: 'less' } })
  const values = fs.existsSync(o + '.values') ? fs.readFileSync(o + '.values', 'utf8').split('\n').filter(s => s).map(Number) : []
  const bytes = new ArrayBuffer(16 + 16 * Math.ceil(values.length / 4))
  new Uint32Array(bytes)[0] = i; new Float32Array(bytes).set(values, 4)
  const buffer = device.createBuffer({ size: bytes.byteLength, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST })
  device.queue.writeBuffer(buffer, 0, bytes)
  pass.setPipeline(pipeline)
  pass.setBindGroup(0, device.createBindGroup({ layout: pipeline.getBindGroupLayout(0), entries: [{ binding: 0, resource: { buffer } }] }))
  pass.draw(3)
}
pass.end()
const row = Math.ceil(w / 64) * 256
const copy = (texture) => {
  const buffer = device.createBuffer({ size: row * h, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ })
  encoder.copyTextureToBuffer({ texture }, { buffer, bytesPerRow: row }, [w, h]); return buffer }
const buffers = [copy(color), copy(numbers)]
device.queue.submit([encoder.finish()])
const [colors, seen] = await Promise.all(buffers.map(async b => { await b.mapAsync(GPUMapMode.READ); return new Uint8Array(b.getMappedRange()) }))

const picture = fs.readFileSync(name + '.ppm').subarray(-w * h * 3)
const clicks = fs.existsSync(name + '.clicks') && fs.readFileSync(name + '.clicks', 'latin1')
let bad = 0, wrong = 0
for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
  const i = y * w + x, j = y * row + 4 * x
  if ([0, 1, 2].some(k => Math.abs(picture[3 * i + k] - colors[j + k]) > 1)) bad++
  if (clicks && +clicks[i] != seen[j]) wrong++ }
console.log(name, bad, 'different pixels,', wrong, 'different objects')
process.exit((bad + wrong) * 200 > w * h ? 1 : 0)
