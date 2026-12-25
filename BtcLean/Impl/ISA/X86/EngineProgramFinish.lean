import BtcLean.Impl.ISA.X86.EngineProgramLeave
import BtcLean.Impl.ISA.X86.EngineWitnessResume

/-!
  # x86-64 NewEngine returns an engine with a witness program

  The caller passes a hash cache and a nil fetcher. The constructor calls the
  output lookup, which answers at once, and returns.

  Checked claims:
  * The lookup writes to memory that the witness helper already used, so the
    constructor data stays.
  * The constructor returns the engine pointer and a nil error to its caller.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded withoutOutputs withOutputs_framed)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.BuildWitness (frame)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap main alt : Word} {s : State}

/-- The lookup and the push of its return link stay in the frame of the witness
helper. -/
private theorem looked (heap : Memory) (sp link bp itab obj : Word) :
    Framed heap (FetchPrevOut.spilled (storeLE 8 heap sp link) (frame sp + 88) bp itab obj)
      (frame sp) 161 := by
  have start : Framed heap (storeLE 8 heap (frame sp + 96) link) (frame sp) 161 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  rw [BuildWitness.link] at start
  have all := ((start.write (off := 88) (v := bp) (width := 8) (by decide)).write (off := 120)
    (v := itab) (width := 8) (by decide)).write (off := 128) (v := obj) (width := 8) (by decide)
  simp only [FetchPrevOut.spilled, BitVec.add_assoc, BitVec.reduceAdd]
  exact all

/-- With a program in the engine, a hash cache and a nil fetcher, the
constructor returns the engine and a nil error. -/
theorem ReadyWith.finishProgram
    (h : ReadyWith model p live sp fs vm pair m r script len cap main alt s)
    (program : readLE model (vm + 392) 8 ≠ 0) (cache : r 10 ≠ 0)
    (fetcher : readLE m (sp + 208#64) 8 = 0)
    (env : Setup p live sp m) (free : StackClearAt true live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut
      (UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size))
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (guard : UserSpan p.readable (r 14 + 16) 8) (stable : RV64.Span live (r 14 + 16) 8)
    (apart : DisjointRead sp 296 (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (stack : r 4 = sp + 200) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns p s (SuccessWith (withoutOutputs model vm)
      p live sp fs vm pair m r script len cap main alt) := by
  obtain ⟨_, rs, fl, heap, _⟩ := s
  obtain ⟨rfl, top, base, thread, rfl, lo, hi, ptr, first, second, data⟩ := h
  dsimp only at top base thread lo hi ptr data
  have image := (env.after data.kept).engine
  have saved := data.saved
  obtain ⟨_, ⟨_, args, fl₁, mem, _⟩, go, rfl, top₁, base₁, tg₁, rfl, lo₁, hi₁, itab, _, _,
      _, rfl⟩ :=
    callFetch (f := fl) image.1 image.2.1 data.engine.1.2.1 env.read env.write top ptr
      (by rw [data.bytes.read 392 8 (by decide)]; exact program)
      (fun zero => cache (saved.hashCache.symm.trans zero)) (saved.itab.trans fetcher) saved.fetcher
  dsimp only at top₁ base₁ tg₁ lo₁ hi₁ itab
  have code := fetch.after data.kept
  have away := (free _ _ code.2.2.1 code.2.2.2).clear.witness
  have pushed : Framed heap (storeLE 8 heap sp (btcdAMD64NewEngineBase + 2217)) (frame sp) 161 := by
    have start : Framed heap (storeLE 8 heap (frame sp + 96) (btcdAMD64NewEngineBase + 2217))
        (frame sp) 161 := Framed.write (by decide) (fun _ _ _ => rfl)
    rwa [BuildWitness.link] at start
  have up : frame sp + 88 + 8 = sp :=
    (BitVec.add_assoc (frame sp) 88 8).trans (BuildWitness.link sp)
  have over : frame sp + 88 + 16 = sp + 8 := by
    conv_rhs => rw [← up, BitVec.add_assoc]
    rfl
  have link : readLE (storeLE 8 heap sp (btcdAMD64NewEngineBase + 2217)) (frame sp + 88 + 8) 8 =
      btcdAMD64NewEngineBase + 2217 := by rw [up]; exact Scan.read_eight ..
  obtain ⟨_, ⟨_, regs, fl₂, out, _⟩, body, _, last, rfl, top₂, base₂, tg₂, rfl, lo₂, hi₂, zero,
      zero₁, zero₂, rfl⟩ :=
    FetchPrevOut.returns_none (sp := frame sp + 88) (f := fl₁) (pushed.mapped away code.1) code.2.1
      (away.storeField 88 48 (by decide)) (read.field 88 48 (by decide))
      (write.field 88 48 (by decide)) (top₁.trans up.symm) (by rw [tg₁, thread]; exact guard)
      (by
        rw [tg₁, thread, up, pushed _ _ (free _ _ stable apart).clear.witness,
          data.kept _ _ stable apart]
        exact room) link (by decide) itab
  dsimp only at top₂ base₂ tg₂ lo₂ hi₂ zero zero₁ zero₂
  have now := data.afterWitness free engine array (looked heap sp
    (btcdAMD64NewEngineBase + 2217) (args 5) 0 (args 7))
  have loaded := env.after now.kept
  have address := now.saved.link.trans (congrArg (readLE m · 8) stack.symm)
  obtain ⟨before, t, trace, ret, stop, pc, rsp, bp, g, segment, l, u, mem, dst, nil, nil'⟩ :=
    leaveFetch (f := fl₂) loaded.engine.1 loaded.engine.2.1 (now.engine.apart loaded.engine.2.2.1)
      now.engine.2.1 env.read (top₂.trans over) now.vmSlot now.saved.bp address canonical
      now.engine.2.2.2 env.flag loaded.disabled (now.engine.apart env.protectedFlag)
      ⟨zero, zero₁, zero₂⟩
  apply Returns.prepend (go.trans (body.tail last))
  refine ⟨before, t, trace, ret, stop, pc, by rw [rsp, stack, BitVec.add_assoc]; rfl, bp,
    g.trans (tg₂.trans (tg₁.trans thread)), segment, l.trans (lo₂.trans (lo₁.trans lo)),
    u.trans (hi₂.trans (hi₁.trans hi)), dst, now.engine.1.1, nil, nil', first, second, ?_⟩
  rw [mem]
  exact now.written (withOutputs_framed _ _ _ _ _) (now.bytes.withOutputs _ _ _)

end BtcLean.Impl.ISA.X86.NewEngine
