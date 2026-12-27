import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.SigCacheCheck

/-!
  # Every run of the method checkSignature of btcd's signature cache

  The method returns the verdict of verifySigCheck for the same check. On a
  hit the cache answers, and the contract of Exists says that the check passes,
  so the verdict is true as well.

  Checked claims:
  * A call that writes its return address and the first bytes of the frame
    keeps the other known words, and slice arguments pass on to callees.
  * The method returns the verdict of verifySigCheck and writes only its
    argument slots.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Method

/-- Four words that were copied from the local hash hold its bytes. -/
private theorem copied {m t : Memory} {sp : Word} {hash : List UInt8} (size : hash.length = 32)
    (stored : Stored (sp + word 88) hash t)
    (held : Segwit.Holds m sp [(0, 8, readLE t (sp + word 88) 8),
      (8, 8, readLE t (sp + word 96) 8), (16, 8, readLE t (sp + word 104) 8),
      (24, 8, readLE t (sp + word 112) 8)]) : Stored sp hash m := by
  have same : ∀ i < 4,
      readLE m (sp + word (8 * i)) 8 = readLE t (sp + word 88 + word (8 * i)) 8 := by
    intro i hi
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    interval_cases i
    · exact held (0, 8, _) (by field_mem)
    · exact held (8, 8, _) (by field_mem)
    · exact held (16, 8, _) (by field_mem)
    · exact held (24, 8, _) (by field_mem)
  intro i hi
  rw [words_copied (heap := m) (m := t) same i (by omega)]
  exact stored i hi

/-- A call that writes only its return address and the first `n` bytes of the
frame, apart from the runtime, keeps the known words outside them. -/
theorem _root_.BtcLean.Impl.ISA.X86.Kept.calledLink {p : Permissions} {H : GoHeap} {L : Layout}
    {sp g base ret : Word} {depth cost more n : Nat} {I : Word → Prop} {start first m heap : Memory}
    {l : Segwit.Fields} {u : State} (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) [(u.regs 4, 8 + n)] more u.mem heap)
    (avoid : Segwit.Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Kept p H L sp g depth I start first l (cost + more) heap := by
  have top := (h.frame.held.base h.frame.held.write).1
  have inner : n ≤ L.top := by unfold Layout.top; omega
  dsimp only at top
  have low : (u.regs 4 + 8).toNat = (u.regs 4).toNat + 8 := by
    rw [at_.up, at_.1.stack]
    have := h.frame.held.deep
    dsimp only at this
    have eight : (8 : Word).toNat = 8 := rfl
    rw [BitVec.toNat_sub, eight]
    omega
  have split : GoEffect p writerAssert H (u.regs 4) [(u.regs 4, 8), (u.regs 4 + 8, n)] more u.mem
      heap := e.wider le_rfl fun x _ off r mem => by
    obtain rfl := List.mem_singleton.mp mem
    have a := off _ (.head _)
    have b := off _ (.tail _ (.head _))
    dsimp only at a b ⊢
    have gap : x - (u.regs 4 + 8) = x - u.regs 4 - 8 := by rw [BitVec.sub_sub]
    rw [gap, BitVec.toNat_sub_of_le (by
      change (8 : Word).toNat ≤ (x - u.regs 4).toNat
      exact a)] at b
    change n ≤ (x - u.regs 4).toNat - 8 at b
    omega
  have e2 := at_.effect (qs := [(sp, n)]) h.frame deep split fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (by rw [at_.1.stack]; exact .refl _)
    exact .inr ⟨_, .head _, by rw [at_.up]; exact .refl _⟩
  refine h.step (rs := [(0, n)]) ?_ avoid (by simpa using .inl ((Nat.zero_add n).trans_le fits))
  simpa [word] using e2

/-- A slice argument of a routine is one of a callee whose frame lies below. -/
theorem _root_.BtcLean.Impl.ISA.SliceArg.within {p : Permissions} {H : GoHeap} {a : StackArea}
    {m : Memory} {ptr len cap : Word} {bytes : List UInt8} {k d top : Nat}
    (sl : SliceArg p H a m ptr len cap bytes) (held : StackArea.Held p H a)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    SliceArg p H (a.callee k d top) m ptr len cap bytes :=
  { sl with source := sl.source.callee held deep fits }

/-- A slice argument at the entry of a routine is one of the functions that it
calls. -/
theorem _root_.BtcLean.Impl.ISA.X86.Kept.argIn {p : Permissions} {H : GoHeap} {L : Layout}
    {sp g base ret ptr len cap : Word} {depth d slots cost : Nat} {I : Word → Prop}
    {start first m : Memory} {l : Segwit.Fields} {u : State} {bytes : List UInt8}
    (h : Kept p H L sp g depth I start first l cost u.mem) (at_ : Enters base ret sp g m u)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top)
    (sl : SliceArg p H ⟨sp, depth, L.top⟩ first ptr len cap bytes) :
    SliceArg p H ⟨u.regs 4, d, slots⟩ u.mem ptr len cap bytes where
  size := sl.size
  room := sl.room
  source := Reads.source ((h.source sl.source).reads.mono fun _ => h.lends at_ deep fits)
  bytes := by
    have small : len.toNat = bytes.length := by
      have := sl.room
      have := cap.isLt
      rw [sl.size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine Eq.trans ?_ sl.bytes
    unfold ShaReply.argument
    congr 1
    funext i
    exact congrArg UInt8.ofBitVec (h.same sl.source i (i.isLt.trans_eq small))

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth dc dv fee feeV : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {sc a k kn kc c cn cc q qc : Word}
  {key sig hash : List UInt8} {v : BitVec 8} {R : StackArea → Memory → Prop}

/-- Every run of the method returns the verdict `v` of verifySigCheck. The
verdict is true exactly if the check passes. -/
theorem method_run
    (enter : GoEnter p H depth 24 here btcdAMD64SigCacheCheck I start s)
    (cache : Cache p lib H dc fee I start sc) (copies : Copies p lib H)
    (moveCode : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove))
    (verifyCode : Linked p I start (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck))
    (user : Canonical p) (deep : 136 + dc + dv ≤ depth) (at0 : s.regs 0 = sc)
    (at3 : s.regs 3 = a) (source : Source p H ⟨s.regs 4, depth, 24⟩ s.mem a 104)
    (holds : Segwit.Holds s.mem a [(8, 8, k), (16, 8, kn), (24, 8, kc), (56, 8, c), (64, 8, cn),
      (72, 8, cc), (80, 8, q), (88, 8, 32)])
    (keyS : SliceArg p H ⟨s.regs 4, depth, 24⟩ s.mem k kn kc key)
    (sigS : SliceArg p H ⟨s.regs 4, depth, 24⟩ s.mem c cn cc sig)
    (hashS : SliceArg p H ⟨s.regs 4, depth, 24⟩ s.mem q 32 qc hash)
    (size : hash.length = 32)
    (record : R ⟨s.regs 4 - word 128, 8 + dc + dv, layout.top⟩ s.mem)
    (passes : ∀ (sp g ret : Word) (l : Segwit.Fields) (cost : Nat) (m : Memory) (u : State),
      Kept p H layout sp g (8 + dc + dv) I start s.mem l cost u.mem →
      Enters btcdAMD64VerifySigCheckBase ret sp g m u →
      R ⟨sp, 8 + dc + dv, layout.top⟩ s.mem → R ⟨u.regs 4, dv, 16⟩ u.mem)
    (verify : ∀ t, GoEnter p H dv 16 btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck I start t →
      t.regs 0 = a → R ⟨t.regs 4, dv, 16⟩ t.mem → feeV ≤ H.room t.mem →
      Served p lib (fun w => Back t w ∧ (w.regs 0).truncate 8 = v ∧
        GoEffect p writerAssert H (t.regs 4) [(t.regs 4, 16)] feeV t.mem w.mem) t)
    (bit : v = 0 ∨ v = 1) (sure : Valid hash sig key ↔ v = 1)
    (room : fee + feeV + fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = v ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] (fee + feeV + fee) s.mem
        t.mem) s := by
  have low : layout.frame ≤ depth := (show 128 ≤ 136 + dc + dv by omega).trans deep
  have wide : 128 + (8 + dc + dv) ≤ depth := by omega
  have kept := Kept.opening (L := layout) (d := 8 + dc + dv) enter wide (by decide)
  have top : s.regs 4 - word 128 + word 128 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 128 + word 136 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 128 + word 128) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have inner {ptr len cap : Word} {bytes : List UInt8}
      (sl : SliceArg p H ⟨s.regs 4, depth, 24⟩ s.mem ptr len cap bytes) :
      SliceArg p H ⟨s.regs 4 - word 128, 8 + dc + dv, layout.top⟩ s.mem ptr len cap bytes :=
    sl.within enter.frame.held wide (by dsimp only; decide)
  have source' : Source p H ⟨s.regs 4 - word 128, 8 + dc + dv, layout.top⟩ s.mem a 104 :=
    source.callee enter.frame.held wide (by dsimp only; decide)
  have hash' := inner hashS
  have apart : q ≠ s.regs 4 - word 128 + word 88 := by
    intro same
    have off := hash'.source.2.2.2 0 (by omega)
    have floor := enter.frame.held.deep
    have bound := (s.regs 4).isLt
    dsimp only at floor
    unfold StackArea.Off at off
    rw [BitVec.add_zero, same] at off
    dsimp only at off
    have gap : s.regs 4 - word 128 + word 88 - (s.regs 4 - word 128 - word (8 + dc + dv)) =
        word (88 + (8 + dc + dv)) := by
      simp only [word, BitVec.ofNat_add]
      abel
    rw [gap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at off
    unfold Layout.top at off
    dsimp only at off
    omega
  refine Served.block (invoke kept cache.check user (by omega) run at0 at3 source'
    (fun f mem => holds f (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with rfl | rfl <;> simp)) apart)
    fun t ⟨m, h, at_, t0, t3, t1⟩ => ?_
  have hashSource := h.source hash'.source
  refine h.moved copies at_ moveCode (by omega) (by decide) 88 t0 t3 (by rw [t1, size]; rfl)
    (by rw [size]; exact of_decide_eq_true rfl) (by rw [size]; decide) hashSource
    (fun i hi => (h.same hash'.source i hi).trans (slice_byte (n := 32) hash'.bytes hi))
    fun t2 run2 h2 stored => ?_
  have h3 := (((h2.peek 112 (by decide)).peek 104 (by decide)).peek 96 (by decide)).peek 88
    (by decide)
  go_forget h3 [(144, 8, a), (136, 8, sc), (128, 8, readLE s.mem (s.regs 4) 8),
    (88, 8, readLE t2.mem (s.regs 4 - word 128 + word 88) 8),
    (96, 8, readLE t2.mem (s.regs 4 - word 128 + word 96) 8),
    (104, 8, readLE t2.mem (s.regs 4 - word 128 + word 104) 8),
    (112, 8, readLE t2.mem (s.regs 4 - word 128 + word 112) 8)]
  refine Served.block (lookup (k := k) (kn := kn) (kc := kc) (c := c) (cn := cn) (cc := cc)
    h3 cache.check user (by omega) run2 source'
    (fun f mem => holds f (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)))
    fun t3 ⟨m3, h5, at5, u0, u3, u1, u7, u6, u8, u9⟩ => ?_
  have h6 := h5.entered at5 (by omega)
  have left := h6.effect.grown.room
  have stored3 : Stored (t3.regs 4 + 8) hash t3.mem := by
    rw [at5.up]
    exact copied size stored fun f mem => h6.holds f (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with rfl | rfl | rfl | rfl <;> simp)
  refine (cache.finds hash sig key t3 (at5.enter h5.frame cache.existsCode (d := dc) (by omega)
    (by decide) (by decide)) u0 size stored3
    (by rw [u3, u1, u7]; exact h6.argIn at5 (by omega) (by decide) (inner sigS))
    (by rw [u6, u8, u9]; exact h6.argIn at5 (by omega) (by decide) (inner keyS))
    (by omega)).bind fun t4 ⟨back4, valid4, effect4⟩ => ?_
  go_forget h5 [(144, 8, a), (136, 8, sc), (128, 8, readLE s.mem (s.regs 4) 8),
    (88, 8, readLE t2.mem (s.regs 4 - word 128 + word 88) 8),
    (96, 8, readLE t2.mem (s.regs 4 - word 128 + word 96) 8),
    (104, 8, readLE t2.mem (s.regs 4 - word 128 + word 104) 8),
    (112, 8, readLE t2.mem (s.regs 4 - word 128 + word 112) 8)]
  have h7 := h5.called at5 (by omega) effect4 (of_decide_eq_true rfl) (by decide)
  have run4 := at5.back back4
  by_cases hit : (t4.regs 0).truncate 8 = 0
  · refine Served.block (missed (a := a) h7 cache.check user (by omega) run4 (by field_mem) hit)
      fun t5 ⟨m5, h8, at8, w0⟩ => ?_
    have h9 := h8.entered at8 (by omega)
    have left9 := h9.effect.grown.room
    refine (verify t5 (at8.enter h8.frame verifyCode (d := dv) (by omega) (by decide)
      (by decide)) w0 (passes _ _ _ _ _ _ _ h9 at8 record) (by omega)).bind
      fun t6 ⟨back6, bit6, effect6⟩ => ?_
    have h10 := h8.calledLink (n := 8) at8 (by omega) effect6 (of_decide_eq_true rfl) (by decide)
    have run6 := at8.back back6
    rcases bit with zero | one
    · refine Served.block (rejected h10 cache.check user enter.canonical run6 (by field_mem)
        (by rw [bit6, zero])) fun t7 ⟨run7, r0, mem7⟩ => .done ⟨by rwa [up] at run7, ?_, ?_⟩
      · rw [r0, zero]
        rfl
      rw [mem7]
      exact (Kept.close enter h10 low).weaken (by omega)
    refine Served.block (accepted (k := k) (kn := kn) (kc := kc) (c := c) (cn := cn) (cc := cc)
      h10 cache.check user (by omega) run6 source'
      (fun f mem => holds f (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      (by rw [bit6, one]; decide)) fun t7 ⟨m7, h11, at11, x0, x3, x1, x7, x6, x8, x9⟩ => ?_
    have h12 := h11.entered at11 (by omega)
    have left12 := h12.effect.grown.room
    have stored7 : Stored (t7.regs 4 + 8) hash t7.mem := by
      rw [at11.up]
      exact copied size stored fun f mem => h12.holds f (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        rcases mem with rfl | rfl | rfl | rfl <;> simp)
    refine (cache.adds hash sig key t7 (at11.enter h11.frame cache.addCode (d := dc) (by omega)
      (by decide) (by decide)) x0 size stored7
      (by rw [x3, x1, x7]; exact h12.argIn at11 (by omega) (by decide) (inner sigS))
      (by rw [x6, x8, x9]; exact h12.argIn at11 (by omega) (by decide) (inner keyS))
      (sure.mpr one) (by omega)).bind fun t8 ⟨back8, effect8⟩ => ?_
    go_forget h11 [(144, 8, a), (136, 8, sc), (128, 8, readLE s.mem (s.regs 4) 8)]
    have h13 := h11.called at11 (by omega) effect8 (of_decide_eq_true rfl) (by decide)
    refine Served.block (added h13 cache.check user enter.canonical (at11.back back8)
      (by field_mem)) fun t9 ⟨run9, r0, mem9⟩ => .done ⟨by rwa [up] at run9, ?_, ?_⟩
    · rw [r0, one]
      rfl
    rw [mem9]
    exact (Kept.close enter h13 low).weaken (by omega)
  go_forget h7 [(144, 8, a), (128, 8, readLE s.mem (s.regs 4) 8)]
  refine Served.block (found h7 cache.check user enter.canonical run4 hit)
    fun t5 ⟨run5, r0, mem5⟩ => .done ⟨by rwa [up] at run5, ?_, ?_⟩
  · rw [r0, sure.mp (valid4 hit)]
    rfl
  rw [mem5]
  exact (Kept.close enter h7 low).weaken (by omega)

end BtcLean.Impl.ISA.X86.SigCache
