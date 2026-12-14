import BtcLean.Impl.ISA.RV64.ExecuteDepthFrame

/-!
  # Boxing the first excess-depth error on RV64

  After the last dispatch only the conversion stub, conversion
  entry and error table are needed in addition to the live method
  images. The response copies the reached local error.

  Checked claims:
  * The retained links, original live inputs and final engine fields
    survive conversion of the linked stack-size error.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}

/-- The depth branch uses just the conversion trampoline, the runtime
entry and the concrete error table. -/
structure DepthImages (p : Permissions) (live : Word → Prop) (old : Word)
    (m : Memory) : Prop where
  /-- The linked stub is executable. -/
  jump : Loaded live old m btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
    (TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
  /-- The checked path reaches this executable runtime entry. -/
  convert : Loaded live old m btcdRV64ConvTBase btcdRV64ConvT
    (TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size)
  /-- The interface table supplies the concrete type. -/
  table : Loaded live old m btcdRV64ErrorITabBase btcdRV64ErrorITab
    (Span p.readable btcdRV64ErrorITabBase btcdRV64ErrorITab.size)

/-- The conversion has returned a nonzero pointer to the three
error words. All three links and the engine fields have survived. -/
def DepthCopy (live : Word → Prop) (m : Memory) (old vm main ra g : Word)
    (size : Nat) (s : State) : Prop :=
  s.pc = btcdRV64EngineStepBase + 1284 ∧ s.regs 2 = base old ∧ s.regs 27 = g ∧
  s.regs 10 ≠ 0 ∧ Spend.ErrorAt s.mem (s.regs 10) 16 0x5a8a0e 38 ∧
  DepthLinks s.mem old ra ∧ DepthFields s.mem vm main size ∧ Preserved live old 296 m s.mem

/-- The linked depth check calls convT for error 16 and receives
the copy at Step's saved continuation with the final counters intact. -/
theorem PushAfter.boxDepth
    (h : PushAfter live m old vm main ra g data index bytes bytes.length capacity.toNat
      1001 1000 0 t)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440) (free : StackClear live old) (clear : Clear old vm 440)
    (box : DepthImages p live old m) (regions : DepthLive live protect old vm)
    (runtime : Runtime p respond protect t) :
    ∃ u, ViaConversion p protect respond (btcdRV64EngineStepBase + 1284) 16 0x5a8a0e 38 t u ∧
      DepthCopy live m old vm main ra g bytes.length u := by
  obtain ⟨pc, rs, out⟩ := t
  have address : pc = btcdRV64EngineStepBase + 214 := h.pc
  subst pc
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have write := region layout.write env.write
  have align := aligned layout.read layout.aligned
  have method := images.method.after h.kept
  have jump := box.jump.after h.kept
  have gap {a : Word} {k : Nat} (span : Span live a k) (away : DisjointRead old 296 a k) :
      DisjointRead (base old) 256 a k :=
    fun j hj => le_trans (by decide : 256 ≤ 296) ((separate (free _ _ span away)).1 j hj)
  have depth : readLE out (vm + 296) 8 = 1001 := by
    simpa [BitVec.add_assoc] using h.header.2.1
  obtain ⟨call, path, target, link, stack, tg, ty, src, same⟩ :=
    stackExcess (r := rs) method.1 method.2.1 read write align
      (gap method.2.2.1 method.2.2.2) jump.1 jump.2.1 (gap jump.2.2.1 jump.2.2.2)
      engine.1.2.1 engine.2.2.1 h.top h.nil h.calls.2.2.1 depth h.fields.2.2.2.2.2
  obtain ⟨links, fields, kept⟩ := h.depthFrame clear free
  rw [← same] at links fields kept
  have entry := box.convert.after kept
  have arg : Span p.readable (call.regs 11) 24 := by
    rw [src]
    exact read.field 224 24 (by decide)
  have object : Spend.ErrorAt call.mem (call.regs 11) 16 0x5a8a0e 38 := by
    rw [same, src]
    exact (depthStores_fields _ _).2
  obtain ⟨u, via, dest, back, thread, keep, nonzero, copy⟩ :=
    convert runtime path target entry.1 entry.2.1 link ty arg object
  obtain ⟨saved, finalFields⟩ := regions.kept keep links fields
  refine ⟨u, via, dest, back.trans stack, thread.trans (tg.trans h.thread), nonzero,
    copy, saved, finalFields, ?_⟩
  intro a j alive outside
  exact (keep.read (regions.outside a j alive outside)).trans (kept a j alive outside)

end BtcLean.Impl.ISA.RV64.Execute
