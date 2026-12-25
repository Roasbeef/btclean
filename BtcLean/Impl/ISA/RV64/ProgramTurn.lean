import BtcLean.Impl.ISA.RV64.ProgramPassed
import BtcLean.Impl.ISA.RV64.ProgramServed
import BtcLean.Impl.ISA.RV64.ScriptHashSelect

/-!
  # Step loads the key hash script of a witness program on RV64

  After verifyWitnessProgram returns, Step selects the third script of the
  engine and gets to the setup of its tokenizer.

  Checked claims:
  * Every run loads the key hash script of the program.
  * The stack then holds the two witness items, and the counters are reset.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner Loading selectScript)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {a : StackArea}
  {g vm main wit pair o arr : Word} {m : Memory} {s : State} {digest : List UInt8}

/-- The state when Step has loaded the key hash script. The middle memory is the
one at the call to verifyWitnessProgram. -/
structure Turned (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm main wit pair o arr : Word) (digest : List UInt8) (m : Memory) (t : State) : Prop where
  /-- The registers. -/
  loading : Loading a g o 25 32 t
  /-- The frame of Step, with its inputs unchanged. -/
  frame : GoFrame p H a g I m t.mem
  /-- The heap that was spent. -/
  grown : H.Grown (verifyCost H) m t.mem
  /-- The new script list. -/
  list : GoOwned p H a I arr 96 t.mem ∧ arr.toNat % 8 = 0 ∧ DisjointRead arr 96 vm 440 ∧
    DisjointRead arr 96 main (24 * 1003)
  /-- The new script. -/
  script : GoOwned p H a I o 32 t.mem ∧ DisjointRead o 32 vm 440 ∧
    DisjointRead o 32 main (24 * 1003) ∧ DisjointRead arr 96 o 32
  /-- The header of the script list, and the script offset. -/
  header : readLE t.mem (vm + word 128) 8 = arr ∧ readLE t.mem (vm + word 136) 8 = 3 ∧
    readLE t.mem (vm + word 144) 8 = 4 ∧ readLE t.mem (vm + word 168) 8 = 0
  /-- The third script. -/
  last : readLE t.mem (arr + word 48) 8 = o ∧ readLE t.mem (arr + word 56) 8 = 25 ∧
    readLE t.mem (arr + word 64) 8 = 32
  /-- It is the key hash script of the program. -/
  stored : Stored o (Script.payToPubKeyHashScript digest) t.mem
  /-- The first two headers are the old ones. -/
  old : ∀ i, i < 48 → t.mem (arr + word i) = m (pair + word i)
  /-- The script index is two, and the counters are reset. -/
  index : readLE t.mem (vm + word 152) 8 = 2 ∧ readLE t.mem (vm + word 160) 8 = 0 ∧
    readLE t.mem (vm + word 376) 8 = 0
  /-- The stack has two items. -/
  count : readLE t.mem (vm + word 296) 8 = 2
  /-- They have the headers of the witness. -/
  placed : Placed m t.mem main wit 2
  /-- The other fields of the engine are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 128 ∨ 176 ≤ off → off + k ≤ 296 ∨ 304 ≤ off →
    off + k ≤ 376 ∨ 384 ≤ off →
    readLE t.mem (vm + word off) k = readLE m (vm + word off) k
  /-- The frame of Step keeps its words above the argument space. -/
  slot : ∀ off, off = 0 ∨ 40 ≤ off → off + 8 ≤ a.top →
    readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8

/-- Every run from the return of verifyWitnessProgram loads the script. -/
theorem loadRun (done : Installed p H ⟨a.sp, a.depth, 40⟩ g (fun x => I x ∨ upper a x) vm main wit
      pair o arr (btcdRV64EngineStepBase + 768) digest m s)
    (f : GoFrame p H a g I m m) (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (slots : 296 ≤ a.top)
    (length : digest.length = 20)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (saved : readLE m (a.sp + word 264) 8 = vm) (plain : readLE m (vm + word 80) 2 = 0)
    (index : readLE m (vm + word 152) 8 = 2 ∧ readLE m (vm + word 160) 8 = 0 ∧
      readLE m (vm + word 376) 8 = 0) :
    CheckedArrives p s (Turned p H a g I vm main wit pair o arr digest m) := by
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  obtain ⟨pc, r, u⟩ := s
  obtain ⟨at1, sp1, g1, nil, fr, outer, grown, list, script, header, last, stored, old, count,
    placed, field⟩ := done
  dsimp only at at1 sp1 g1 nil fr outer grown list script header last stored old count placed field
  subst pc
  have fu : GoFrame p H a g I m u := f.grow grown fun x mem => fr.same x (.inl mem)
  have high (off : Nat) (above : 40 ≤ off) (fits : off + 8 ≤ a.top) :
      readLE u (a.sp + word off) 8 = readLE m (a.sp + word off) 8 := by
    have h := ScriptHash.inner (I := I) (o := a.sp + word 40) (k := a.top - 40) (off := off - 40)
      (size := 8)
      (by
        have := ((f.held.base f.held.read).field 40 (a.top - 40) (by omega)).1
        exact this) (by omega)
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, show 40 + (off - 40) = off by omega] at h
    exact fr.read h
  refine follow (programDone (step.now fu) step.1 read f.aligned sp1 nil
    ((high 264 (by decide) (by omega)).trans saved)) ?_
  rintro ⟨pc, r2, u2⟩ ⟨at2, sp2, g2, engine, mem⟩
  dsimp only at at2 sp2 g2 engine mem
  subst pc mem
  have stay (off k : Nat) (fits : off + k ≤ 440) (x1 : off + k ≤ 128 ∨ 152 ≤ off)
      (x2 : off + k ≤ 296 ∨ 304 ≤ off) := field off k fits x1 x2
  have slice : NewEngine.SliceAt u2 (arr + word (24 * 2)) o 25 32 := by
    simp only [NewEngine.SliceAt, BitVec.add_assoc]
    refine ⟨?_, last.2.1, last.2.2⟩
    exact last.1
  have gap : DisjointRead vm 440 arr (24 * 3) := by
    simpa using list.2.2.1.flip.field 0 72 (by decide)
  refine follow (selectScript (k := 2) (c := 3) (step.now fu) step.1 (code step.2.1) own.read
    own.write align engine ((stay 152 8 (by decide) (by decide) (by decide)).trans index.1)
    header.2.1 (by decide) (by decide) header.1
    ((stay 80 2 (by decide) (by decide) (by decide)).trans plain) slice (by decide) gap
    (front list.1.read (by decide)) list.2.1) ?_
  rintro ⟨pc, r3, w⟩ ⟨at3, sp3, g3, z1, z2, z3, d, l, c, mem⟩
  dsimp only at at3 sp3 g3 z1 z2 z3 d l c mem
  have byte (x : Word) (far : 440 ≤ (x - vm).toNat) : w x = u2 x := by
    have one : Changes [(vm, 440)] u2 w := by
      rw [mem]
      exact .store (List.mem_singleton_self _) (off := 168) (by decide) rfl _ _
    refine one x fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact far
  have outside {b : Word} {k : Nat} (away : DisjointRead vm 440 b k) :
      readLE w b k = readLE u2 b k := by
    rw [mem]
    exact (away.storeField 168 8 (by decide)).read_store _ _
  have fieldW (off k : Nat) (fits : off + k ≤ 440) (far : off + k ≤ 168 ∨ 176 ≤ off) :
      readLE w (vm + word off) k = readLE u2 (vm + word off) k := by
    rw [mem]
    refine DisjointRead.read_store (fun i hi => ?_) _ _
    have := own.read.1
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, show BitVec.toNat (168 : Word) = 168 from rfl]
    omega
  obtain ⟨fw, grownW⟩ := fu.quiet (fun x mine => byte x (own.records mine))
    fun x mem => byte x (own.apart x mem)
  have lift {b : Word} {n : Nat}
      (object : GoOwned p H ⟨a.sp, a.depth, 40⟩ (fun x => I x ∨ upper a x) b n u2)
      (free : Span a.Off b n) : GoOwned p H a I b n w :=
    { object.after grownW with off := free, apart := fun x mem => object.apart x (.inl mem) }
  have total : H.Grown (verifyCost H) m w := by simpa using grown.trans grownW
  have frameGap (off : Nat) (fits : off + 8 ≤ a.top) : DisjointRead vm 440 (a.sp + word off) 8 :=
    (own.frame f (by omega)).flip
  have away {b : Word} {n : Nat} (gap : DisjointRead b n vm 440) (i : Nat) (hi : i < n) :
      440 ≤ (b + word i - vm).toNat := gap.flip i hi
  refine ⟨_, .refl, ⟨at3, sp3.trans sp2, g3.trans (g2.trans g1), ⟨z1, z2, z3⟩, ⟨d, l, c⟩⟩, fw,
    total, ⟨lift list.1 ?_, list.2⟩, ⟨lift script.1 ?_, script.2⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    fun i hi => ?_, fun i hi => ?_, ⟨?_, ?_, ?_⟩, ?_, fun j lt x mem' => ?_,
    fun off k fits x1 x2 _ => ?_, fun off low fits => ?_⟩
  · exact upperOff f slots list.1
  · exact upperOff f slots script.1
  · exact (fieldW 128 8 (by decide) (by decide)).trans header.1
  · exact (fieldW 136 8 (by decide) (by decide)).trans header.2.1
  · exact (fieldW 144 8 (by decide) (by decide)).trans header.2.2
  · rw [mem]
    exact Scan.read_eight ..
  · exact (outside (list.2.2.1.flip.field 48 8 (by decide))).trans last.1
  · exact (outside (list.2.2.1.flip.field 56 8 (by decide))).trans last.2.1
  · exact (outside (list.2.2.1.flip.field 64 8 (by decide))).trans last.2.2
  · have small : i < 32 := by
      rw [Spend.keyHashLength length] at hi
      omega
    exact (byte _ (away script.2.1 i small)).trans (stored i hi)
  · exact (byte _ (away list.2.2.1 i (by omega))).trans (old i hi)
  · exact (fieldW 152 8 (by decide) (by decide)).trans
      ((stay 152 8 (by decide) (by decide) (by decide)).trans index.1)
  · exact (fieldW 160 8 (by decide) (by decide)).trans
      ((stay 160 8 (by decide) (by decide) (by decide)).trans index.2.1)
  · exact (fieldW 376 8 (by decide) (by decide)).trans
      ((stay 376 8 (by decide) (by decide) (by decide)).trans index.2.2)
  · exact (fieldW 296 8 (by decide) (by decide)).trans count
  · have h := placed j lt x mem'
    obtain ⟨fits, -, eq⟩ := small_x mem'
    have e : main + word (24 * j) + x = main + word (24 * j + x.toNat) := by
      conv_lhs => rw [eq]
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    rw [e] at h ⊢
    exact (outside (apart.flip.field _ 8 (by omega))).trans h
  · exact (fieldW off k fits (by omega)).trans (stay off k fits (by omega) x2)
  rcases low with rfl | low
  · have h := outside (frameGap 0 (by omega))
    simp only [word, BitVec.add_zero] at h ⊢
    exact h.trans outer
  exact (outside (frameGap off fits)).trans (high off low fits)

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
