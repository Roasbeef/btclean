import BtcLean.Impl.ISA.X86.EcdsaDispatch
import BtcLean.Impl.ISA.X86.SigCacheRun

/-!
  # CheckSignature of btcd on x86-64 with a signature cache

  With a cache CheckSignature calls the method checkSignature of the cache,
  which returns the verdict of VerifySigCheck. The base verifier and the
  multisig loop both parse the key first, so an ECDSA key never has the 32
  bytes of a BIP340 key, and a hit of the cache stands for an ECDSA check that
  passed.

  Checked claims:
  * With a cache the routine calls its method and returns what it returns,
    also for a caller that grants it no argument slots.
  * Every run from the entry with a cache, or without one, returns the verdict
    of an ECDSA check.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Ecdsa (Record verdict verifySigCheck_run checkSignature_run)
open BtcLean.Impl.ISA.X86.Ecdsa.Dispatch (here layout)

set_option maxRecDepth 32768

/-- A slice whose bytes the routine reads is a slice argument. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Ecdsa.Slice.arg {p : Permissions} {H : GoHeap}
    {a : StackArea} {m : Memory} {ptr len cap : Word} {bytes : List UInt8}
    (sl : Slice (Reads p H a m) m ptr len cap bytes) : SliceArg p H a m ptr len cap bytes where
  size := sl.size
  room := sl.room.1
  source := Reads.source sl.span
  bytes := ShaReply.reads sl.size (by have := sl.room.2; have := sl.room.1; omega) sl.bytes

namespace Dispatch

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State}

/-- From its entry with a cache in the first register, the routine calls the
method checkSignature of the cache with both registers unchanged. -/
theorem cached (h : Kept p H layout sp g depth I start first [(24, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CheckSignature)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 24) g s) (cache : s.regs 0 ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(24, 8, link)] 0 m ∧
      Enters btcdAMD64SigCacheCheckBase (here + 24) sp g m u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 24) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 24).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 24 - 8 = sp + word 16 := by rw [word, word]; bv_decide
  have down : sp + word 16 - 16 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 16 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  have nonzero : (s.regs 0 == 0) = false := beq_eq_false_iff_ne.mpr cache
  simp only [down, nonzero, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
  go_forget h [(24, 8, link)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- After the method of the cache the routine returns its result to its
caller, with the memory unchanged. -/
theorem returned (h : Kept p H layout sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckSignature)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 24) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 24#64) 8 = link := h.holds (24, 8, link) (by field_mem)
  go_step text run [link']
  exact ⟨h.get user 16 8 (by decide), h.get user 24 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

/-- The frame of the routine without argument slots, for a caller that keeps
the words above the return address. -/
abbrev bare : Layout := ⟨24, 0⟩

/-- From its entry with a cache in the first register, the routine with the
frame `bare` calls the method checkSignature of the cache with both registers
unchanged. -/
theorem cachedBare (h : Kept p H bare sp g depth I start first [(24, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CheckSignature)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 24) g s) (cache : s.regs 0 ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H bare sp g depth I start first [(24, 8, link)] 0 m ∧
      Enters btcdAMD64SigCacheCheckBase (here + 24) sp g m u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 24) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 24).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 24 - 8 = sp + word 16 := by rw [word, word]; bv_decide
  have down : sp + word 16 - 16 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 16 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  have nonzero : (s.regs 0 == 0) = false := beq_eq_false_iff_ne.mpr cache
  simp only [down, nonzero, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
  go_forget h [(24, 8, link)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- After the method of the cache the routine with the frame `bare` returns its
result to its caller, with the memory unchanged. -/
theorem returnedBare (h : Kept p H bare sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckSignature)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 24) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 24#64) 8 = link := h.holds (24, 8, link) (by field_mem)
  go_step text run [link']
  exact ⟨h.get user 16 8 (by decide), h.get user 24 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end Dispatch

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d dc fee feeC : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {a sc : Word} {key der msg : List UInt8}

/-- Every run of CheckSignature with a cache that finds only checks that pass
returns the verdict of the ECDSA check. The record names the signature again as
the one for the cache, and the key does not have 32 bytes. -/
theorem checkSignature_cached
    (enter : GoEnter p H depth 24 here btcdAMD64CheckSignature I start s)
    (needs : Ecdsa.Needs p lib H d fee I start) (cache : Cache p lib H dc feeC I start sc)
    (copies : Copies p lib H)
    (moveCode : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove))
    (deep : 256 + dc + d ≤ depth) (at0 : s.regs 0 = sc) (nonzero : sc ≠ 0)
    (at_ : s.regs 3 = a) (record : Record p H ⟨s.regs 4, depth, 24⟩ s.mem a key der msg)
    (sig0 : readLE s.mem (a + word 56) 8 = readLE s.mem (a + word 32) 8)
    (sig1 : readLE s.mem (a + word 64) 8 = readLE s.mem (a + word 40) 8)
    (sig2 : readLE s.mem (a + word 72) 8 = readLE s.mem (a + word 48) 8)
    (size : msg.length = 32) (few : key.length ≤ 520) (short : der.length < 520)
    (parses : key.length ≠ 32) (room : feeC + fee + feeC ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = verdict key der msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] (feeC + fee + feeC) s.mem
        t.mem) s := by
  have low : layout.frame ≤ depth := (show 24 ≤ 256 + dc + d by omega).trans deep
  have wide : 24 + (232 + dc + d) ≤ depth := by omega
  have kept := Kept.opening (L := layout) (d := 232 + dc + d) enter wide (by decide)
  have top : s.regs 4 - word 24 + word 24 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 24 + word 32 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 24 + word 24) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have record1 := record.within enter.frame wide (show layout.top ≤ 24 + 24 by decide)
  have fields := record1.slices
  obtain ⟨k, kn, kc, e, en, ec, q, qn, qc, holds, ks, es, qs⟩ := fields
  have hq : qn = 32 := by rw [qs.size, size]; rfl
  subst hq
  refine Served.block (Dispatch.cached kept needs.dispatch needs.user (by omega) run
    (at0 ▸ nonzero)) fun t ⟨m, h, at', t0, t3⟩ => ?_
  have h1 := h.entered at' (by omega)
  have left := h1.effect.grown.room
  have method := at'.enter h.frame cache.check (d := 224 + dc + d) (slots := 24) (by omega)
    (by decide) (by decide)
  have record2 := record1.callee h1 at' (d := 224 + dc + d) (slots := 24) (by omega) (by decide)
  have load (off : Nat) {x : Word} (fits : off + 8 ≤ 104)
      (known : readLE s.mem (a + BitVec.ofNat 64 off) 8 = x) :
      readLE t.mem (a + BitVec.ofNat 64 off) 8 = x :=
    (h1.load record1.source off 8 fits).trans known
  have held : Segwit.Holds t.mem a [(8, 8, k), (16, 8, kn), (24, 8, kc), (56, 8, e),
      (64, 8, en), (72, 8, ec), (80, 8, q), (88, 8, 32)] := by
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact load 8 (by decide) (holds (8, 8, k) (by field_mem))
    · exact load 16 (by decide) (holds (16, 8, kn) (by field_mem))
    · exact load 24 (by decide) (holds (24, 8, kc) (by field_mem))
    · exact load 56 (by decide) (sig0.trans (holds (32, 8, e) (by field_mem)))
    · exact load 64 (by decide) (sig1.trans (holds (40, 8, en) (by field_mem)))
    · exact load 72 (by decide) (sig2.trans (holds (48, 8, ec) (by field_mem)))
    · exact load 80 (by decide) (holds (80, 8, q) (by field_mem))
    · exact load 88 (by decide) (holds (88, 8, 32) (by field_mem))
  refine (method_run (R := fun area m => Record p H area m a key der msg) method cache copies
    moveCode needs.check needs.user (dv := 88 + d) (by omega) (t0.trans at0) (t3.trans at_)
    record2.source held (h1.slice_in at' (by omega) (by decide) ks).arg
    (h1.slice_in at' (by omega) (by decide) es).arg (h1.slice_in at' (by omega) (by decide) qs).arg
    size
    (record2.within method.frame (by dsimp only; omega) (by dsimp only; decide))
    (fun _ _ _ _ _ _ _ kept enters r => r.callee kept enters (by omega) (by decide))
    (fun _ e' a' r' room' => (verifySigCheck_run e' needs le_rfl a' r' size few short
      room').bind fun w ⟨back, bit, effect⟩ => .done ⟨back, bit, effect.mono fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_, .head _, 8, rfl, by dsimp only; omega⟩⟩)
    (by unfold verdict; split <;> simp) (fun valid => ?_) (by omega)).bind
    fun u ⟨back, bit, effect⟩ => ?_
  · unfold Valid at valid
    split at valid
    · exact absurd ‹_› parses
    simp [verdict, valid]
  have h2 := h.called at' (by omega) effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (Dispatch.returned h2 needs.dispatch needs.user enter.canonical
    (at'.back back)) fun v ⟨run, v0, mem_⟩ => .done ⟨by rwa [up] at run, by rw [v0, bit], ?_⟩
  rw [mem_]
  simpa using Kept.close enter h2 low

/-- Every run of CheckSignature returns the verdict of the ECDSA check, both
without a cache and with a cache that finds only checks that pass. -/
theorem checkSignature_held
    (enter : GoEnter p H depth 24 here btcdAMD64CheckSignature I start s)
    (needs : Ecdsa.Needs p lib H d fee I start) (cache : Held p lib H dc feeC I start (s.regs 0))
    (copies : Copies p lib H)
    (moveCode : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove))
    (deep : 256 + dc + d ≤ depth) (at_ : s.regs 3 = a)
    (record : Record p H ⟨s.regs 4, depth, 24⟩ s.mem a key der msg)
    (sig0 : readLE s.mem (a + word 56) 8 = readLE s.mem (a + word 32) 8)
    (sig1 : readLE s.mem (a + word 64) 8 = readLE s.mem (a + word 40) 8)
    (sig2 : readLE s.mem (a + word 72) 8 = readLE s.mem (a + word 48) 8)
    (size : msg.length = 32) (few : key.length ≤ 520) (short : der.length < 520)
    (parses : key.length ≠ 32) (room : feeC + fee + feeC ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = verdict key der msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] (feeC + fee + feeC) s.mem
        t.mem) s := by
  rcases cache with none | ⟨nonzero, cache⟩
  · refine (checkSignature_run enter needs (by omega) none at_ record size few short
      (by omega)).bind fun t ⟨back, bit, effect⟩ => .done ⟨back, bit, effect.weaken (by omega)⟩
  exact checkSignature_cached enter needs cache copies moveCode deep rfl nonzero at_ record sig0
    sig1 sig2 size few short parses room

end BtcLean.Impl.ISA.X86.SigCache
