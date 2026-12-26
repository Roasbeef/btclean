import BtcLean.Impl.ISA.RV64.EngineProgramStored

/-!
  # RV64 NewEngine returns an engine with a witness program

  The caller passes a hash cache and a nil fetcher. The constructor calls the
  output lookup, which answers at once, and returns.

  Checked claims:
  * The lookup writes below the constructor and to two outgoing argument slots,
    so the constructor data stays.
  * The constructor returns the engine pointer and a nil error to its caller.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory} {r : Nat → Word}
  {sp vm pair script len cap main alt link obj a off : Word} {n : Nat} {s : State}

/-- The stack pointer of the output lookup. -/
def lookup (sp : Word) : Word := sp + (-128)

private theorem lookup_top (sp : Word) : lookup sp + 128 = sp := by
  unfold lookup
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The memory of the lookup is memory that the parser calls already used. -/
theorem lookup_apart (away : Clear sp a n) : DisjointRead (lookup sp) 168 a n := by
  intro i bound
  have low : 248 ≤ (a + BitVec.ofNat 64 i - child sp).toNat := away.2.1 i bound
  have high : 296 ≤ (a + BitVec.ofNat 64 i - sp).toNat := away.1 i bound
  have first : a + BitVec.ofNat 64 i - child sp = a + BitVec.ofNat 64 i - lookup sp + 96 := by
    unfold child lookup
    generalize a + BitVec.ofNat 64 i = x
    bv_decide
  have second : a + BitVec.ofNat 64 i - sp = a + BitVec.ofNat 64 i - lookup sp + (-128) := by
    unfold lookup
    generalize a + BitVec.ofNat 64 i = x
    bv_decide
  rw [first] at low
  rw [second] at high
  generalize a + BitVec.ofNat 64 i - lookup sp = d at low high ⊢
  rw [BitVec.toNat_add, show (96 : Word).toNat = 96 from rfl] at low
  rw [BitVec.toNat_add, show (-128 : Word).toNat = 2 ^ 64 - 128 from by decide] at high
  have := d.isLt
  omega

/-- The lookup leaves the constructor slots above its arguments alone. -/
theorem lookup_slots (low : 40 ≤ off.toNat) (high : off.toNat + n ≤ 296) :
    readLE (FetchPrevOut.spilled heap (lookup sp) link 0 obj) (sp + off) n =
      readLE heap (sp + off) n := by
  apply FetchPrevOut.spilled_framed
  intro i bound
  have addr : sp + off + BitVec.ofNat 64 i - lookup sp = 128 + (off + BitVec.ofNat 64 i) := by
    unfold lookup
    generalize BitVec.ofNat 64 i = x
    bv_decide
  rw [addr, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 168 ≤ (128 + (off.toNat + i % 2^64) % 2^64) % 2^64
  omega

/-- The lookup leaves the constructor's return link alone. -/
theorem lookup_link :
    readLE (FetchPrevOut.spilled heap (lookup sp) link 0 obj) sp 8 = readLE heap sp 8 := by
  have top := lookup_top sp
  have h : readLE (FetchPrevOut.spilled heap (lookup sp) link 0 obj) (lookup sp + 128) 8 =
      readLE heap (lookup sp + 128) 8 := by
    unfold FetchPrevOut.spilled
    generalize lookup sp = low
    rw [show storeLE 8 heap low link = storeLE 8 heap (low + 0) link by simp,
      show ∀ m, storeLE 8 m low link = storeLE 8 m (low + 0) link by simp]
    simp (disch := decide) only [DisjointRead.read_field]
  rwa [top] at h

/-- The parser and constructor permissions cover the memory of the lookup. -/
theorem lookup_region {allow : Word → Prop} (low : Span allow (child sp) 248)
    (high : Span allow sp 296) : Span allow (lookup sp) 168 := by
  have start : child sp + BitVec.ofNat 64 96 = lookup sp := by unfold child lookup; bv_decide
  have base : (lookup sp).toNat = (child sp).toNat + 96 := by
    have := low.1
    rw [← start, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have top : sp.toNat = (lookup sp).toNat + 128 := by
    have := low.1
    conv_lhs => rw [← lookup_top sp]
    rw [BitVec.toNat_add, show (128 : Word).toNat = 128 from rfl]
    omega
  refine ⟨by have := high.1; omega, fun i bound => ?_⟩
  by_cases inside : i < 152
  · have h := low.2 (96 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, start] at h
  have h := high.2 (i - 128) (by omega)
  have eq : lookup sp + BitVec.ofNat 64 i = sp + BitVec.ofNat 64 (i - 128) := by
    conv_rhs => rw [← lookup_top sp]
    rw [BitVec.add_assoc]
    apply congrArg (lookup sp + ·)
    change _ = BitVec.ofNat 64 128 + _
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
  rwa [eq]

/-- With a program in the engine, a hash cache and a nil fetcher, the
constructor returns the engine and a nil error. -/
theorem ReadyWith.finishProgram
    (h : ReadyWith model p live sp vm pair m r script len cap main alt s)
    (program : readLE model (vm + 392) 8 ≠ 0) (cache : r 17 ≠ 0) (fetcher : r 9 = 0)
    (env : Setup p live sp m) (free : StackClear live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (read : Span p.readable (lookup sp) 168) (write : Span p.writable (lookup sp) 168)
    (guard : DataAccess p.readable (r 27 + 16) 8) (stable : Span live (r 27 + 16) 8)
    (apart : DisjointRead sp 296 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1) :
    Returns p s (SuccessWith (withoutOutputs model vm)
      p live sp vm pair m r script len cap main alt) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, top, thread, ptr, first, second, data⟩ := h
  dsimp only at addr top thread ptr data
  subst pc
  have image := (env.after data.kept).engine
  have saved := data.saved
  obtain ⟨⟨pc, args, mem⟩, go, dest, link, top', tg, itab, _, same, -⟩ :=
    callFetch image.1 image.2.1 data.engine.1.2.1 data.engine.2.2.1 env.read env.aligned top ptr
      (by rw [data.bytes.read 392 8 (by decide)]; exact program)
      (fun zero => cache (saved.hashCache.symm.trans zero)) (saved.itab.trans fetcher) saved.fetcher
  dsimp only at dest link top' tg itab same
  subst pc mem
  have code := fetch.after data.kept
  have low : (lookup sp).toNat % 8 = 0 := by
    have := env.aligned
    unfold lookup
    rw [BitVec.toNat_add, show (-128 : Word).toNat = 2 ^ 64 - 128 from by decide]
    omega
  have safe := lookup_apart (free _ _ code.2.2.1 code.2.2.2)
  obtain ⟨before, ⟨pc, regs, mem⟩, body, _, last, back, rsp, tls, zero, zero₁, zero₂, eq⟩ :=
    FetchPrevOut.returns_none code.1 code.2.1 safe read write low (top'.trans (lookup_top sp).symm)
      (by rw [tg, thread]; exact guard)
      (by rw [tg, thread, top', data.kept _ _ stable apart]; exact room) itab
      (by rw [link]; decide)
  dsimp only at back rsp tls zero zero₁ zero₂ eq
  rw [link] at back
  subst pc mem
  have now := data.quiet (out := FetchPrevOut.spilled heap (lookup sp) (args 1) 0 (args 13))
    free engine array
    (fun _ _ away => FetchPrevOut.spilled_framed _ _ _ _ _ _ _ (lookup_apart away))
    (fun _ _ lo hi => lookup_slots (by omega) hi) lookup_link
  have loaded := env.after now.kept
  obtain ⟨last', t, trace, ret, stop, pc, sp', g', mem, dst, nil, nil'⟩ :=
    leaveFetch loaded.engine.1 loaded.engine.2.1 (now.engine.apart loaded.engine.2.2.1)
      now.engine.2.1 now.engine.2.2.1 env.read env.aligned (rsp.trans top') now.vmSlot
      (by simpa using now.saved.link) even (by simpa using now.engine.2.2.2.field 0 8 (by decide))
      env.flag loaded.disabled (now.engine.apart env.protectedFlag) ⟨zero, zero₁, zero₂⟩
  apply Returns.prepend (go.trans (body.tail last))
  refine ⟨last', t, trace, ret, stop, pc, sp'.trans stack.symm,
    g'.trans (tls.trans (tg.trans thread)), dst, now.engine.1.1, nil, nil', first, second, ?_⟩
  rw [mem]
  exact now.written (withOutputs_framed _ _ _ _ _) (now.bytes.withOutputs _ _ _)

end BtcLean.Impl.ISA.RV64.NewEngine
