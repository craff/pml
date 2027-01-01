// node run.mjs name width height [variables…]: draw name.wgsl with the card, and compare with name.ppm
import { create, globals } from 'webgpu'; import fs from 'fs';
Object.assign(globalThis, globals);
const [name,w_,h_,...vals]=process.argv.slice(2); const w=+w_,h=+h_;
const gpu=create([]); const ad=await gpu.requestAdapter(); if(!ad){console.log('no adapter');process.exit(2)}
const dev=await ad.requestDevice(); const code=fs.readFileSync(name+'.wgsl','utf8');
const mod=dev.createShaderModule({code}); const info=await mod.getCompilationInfo(); for(const m of info.messages) console.log(m.type,m.lineNum,m.message); if(info.messages.length)process.exit(1);
const pipe=dev.createRenderPipeline({layout:'auto',vertex:{module:mod},fragment:{module:mod,targets:[{format:'rgba8unorm'}]},primitive:{topology:'triangle-list'}});
const tex=dev.createTexture({size:[w,h],format:'rgba8unorm',usage:GPUTextureUsage.RENDER_ATTACHMENT|GPUTextureUsage.COPY_SRC});
const row=Math.ceil(w*4/256)*256; const buf=dev.createBuffer({size:row*h,usage:GPUBufferUsage.COPY_DST|GPUBufferUsage.MAP_READ});
const enc=dev.createCommandEncoder(); const p=enc.beginRenderPass({colorAttachments:[{view:tex.createView(),loadOp:'clear',storeOp:'store'}]}); p.setPipeline(pipe);
if(vals.length){const f=new Float32Array(Math.ceil(vals.length/4)*4); f.set(vals.map(Number)); const u=dev.createBuffer({size:f.byteLength,usage:GPUBufferUsage.UNIFORM|GPUBufferUsage.COPY_DST}); dev.queue.writeBuffer(u,0,f);
 p.setBindGroup(0,dev.createBindGroup({layout:pipe.getBindGroupLayout(0),entries:[{binding:0,resource:{buffer:u}}]}));}
p.draw(3); p.end(); enc.copyTextureToBuffer({texture:tex},{buffer:buf,bytesPerRow:row},[w,h]); dev.queue.submit([enc.finish()]);
await buf.mapAsync(GPUMapMode.READ); const d=new Uint8Array(buf.getMappedRange()); const o=Buffer.alloc(w*h*3);
for(let y=0;y<h;y++)for(let x=0;x<w;x++)for(let k=0;k<3;k++)o[3*(y*w+x)+k]=d[y*row+4*x+k];
const ref=fs.readFileSync(name+'.ppm').subarray(-w*h*3); let bad=0;
for(let i=0;i<w*h;i++) if([0,1,2].some(k=>Math.abs(ref[3*i+k]-o[3*i+k])>1)) bad++;
console.log(name, bad, 'different pixels'); process.exit(bad*500>w*h?1:0);
