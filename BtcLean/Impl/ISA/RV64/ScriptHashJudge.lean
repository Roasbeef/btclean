import BtcLean.Impl.ISA.RV64.ScriptHashSteps
import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Script.Spend.ScriptPathSpend

/-!
  # The locking script of a P2SH output on RV64

  Checked claims:
  * Every run executes OP_HASH160, the push of the commitment and OP_EQUAL.
  * The Boolean on the stack then says if the top item hashes to the
    commitment.
  * The premises of the loop hold again.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word sliceBase sliceCapacity payloadBase_eq)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra data cap value vcap : Word}
  {digest item : List UInt8} {step : State} {depth d e k fee n : Nat}

/-- The index store keeps the other fields. -/
theorem index_kept (heap : Memory) (n : Word) :
    EngineKept vm heap (storeLE 8 heap (vm + 160) n) := fun _ _ fits token _ _ =>
  (field_apart (at_ := 160) (size := 8) fits (by omega) (by decide)).read_store _ _

/-- A header in an unchanged slot. -/
theorem kept_slice {a b : Memory} {i : Nat} {x y z : Word} (same : PriorSlots main n a b)
    (lt : i < n) (h : SliceAt a (StackPush.slot main i) x y z) :
    SliceAt b (StackPush.slot main i) x y z :=
  ⟨(same i lt 0 (by decide)).trans h.1, (same i lt 8 (by decide)).trans h.2.1,
    (same i lt 16 (by decide)).trans h.2.2⟩

/-- Fewer slots. -/
theorem fewer_slots {a b : Memory} {i : Nat} (same : PriorSlots main n a b) (le : i ≤ n) :
    PriorSlots main i a b := fun j hj => same j (by omega)

/-- The index store keeps every slot. -/
theorem index_slots (apart : DisjointRead main (24 * 1003) vm 440) (le : n ≤ 1003) (heap : Memory)
    (x : Word) : PriorSlots main n heap (storeLE 8 heap (vm + 160) x) :=
  priorSlots_index apart.flip le heap x

/-- An object of the routine becomes a fixed input of the loop. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Execute.World.fix {o : Word} {bytes : List UInt8}
    (w : World p H I m old g vm pair main depth)
    (own : GoOwned p H ⟨base old, depth, 392⟩ I o n m)
    (miss : DisjointRead o n vm 440 ∧ DisjointRead o n main (24 * 1003))
    (script : ParseInput p I m old g data cap bytes) :
    World p H (fun x => I x ∨ Inner o n x) m old g vm pair main depth :=
  w.protect (fun x mem => by rw [← inner_at (o := o) x]; exact own.off.2 _ mem)
    (fun x mem => by rw [← inner_at (o := o) x]; exact own.safe.2 _ mem)
    (fun _ mem => inner_apart miss.1.flip mem) (fun _ mem => inner_apart miss.2.flip mem) script

/-- From the first opcode of the locking script, every run gets to its end. -/
theorem judgeRun (make : CreatesHash p lib H) (hash : Hashes160 p lib H e fee)
    (makes : GoType.Makes p lib H k)
    (w : World p H I m old g vm pair main depth)
    (deep : 432 ≤ depth ∧ 288 + e ≤ depth ∧ 296 + k ≤ depth)
    (code : Handlers p I m) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (size : digest.length = 20)
    (script : ParseInput p I m old g data cap ([0xa9, 0x14] ++ digest ++ [0x87]))
    (ready : PushReady (fun x => I x ∨ H.records x) m old vm main ra g data 1
      ([0xa9, 0x14] ++ digest ++ [0x87]) 0 cap.toNat (d + 1) 0 0 step)
    (bound : d + 2 ≤ 1000)
    (elem : SliceAt step.mem (StackPush.slot main d) value (word item.length) vcap)
    (input : Span I value item.length ∧ Span p.readable value item.length)
    (contents : ∀ i (hi : i < item.length), m (value + word i) = item[i].toBitVec)
    (fits : item.length ≤ vcap.toNat ∧ vcap.toNat < 2 ^ 63)
    (room : H.charge 20 + fee + H.charge 1 ≤ H.room m)
    (next : ∀ u ptr bit, bit = decide (Hash160.hash160 item = digest) →
      Advanced p H I m step.mem old g vm pair main ra data 1 ([0xa9, 0x14] ++ digest ++ [0x87])
        depth 23 cap.toNat (d + 1) 2 2 (H.charge 20 + fee + H.charge 1) d u →
      (bit = true → GoOwned p H ⟨base old, depth, 392⟩ I ptr 1 u.mem ∧ u.mem ptr = 1 ∧
        DisjointRead ptr 1 vm 440 ∧ DisjointRead ptr 1 main (24 * 1003)) →
      SliceAt u.mem (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat) →
      Served p lib post u) :
    Served p lib post step := by
  have length : ([0xa9, 0x14] ++ digest ++ [0x87]).length = 23 := by simp [size]
  have parsed : Script.Token.read 0x14 (digest ++ [0x87]) = some (⟨0x14, digest⟩, [0x87]) := by
    have h := Script.Token.read_pushEncoding (data := digest) (by omega) [0x87]
    rwa [size] at h
  have whole : Spend.Parses (0x14 :: (digest ++ [0x87])) := by
    have h : Spend.Parses (0xa9 :: 0x14 :: (digest ++ [0x87])) := script.valid
    obtain ⟨token, rest, read, ok⟩ := (Spend.parses_cons ..).mp h
    rw [Script.Interpreter.Token.read_of_lt (by decide)] at read
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    exact ok
  generalize form : [0xa9, 0x14] ++ digest ++ [0x87] = bytes at *
  have valid : ScriptIndex 1 := by
    unfold ScriptIndex
    decide
  -- OP_HASH160.
  refine hashStep make hash w ⟨deep.1, deep.2.1⟩ code aligned apart script ready valid (by omega)
    (by decide) (by omega) (by omega) (by subst form; rfl) elem input contents fits (by omega)
    fun u1 left adv1 own1 miss1 digest1 item1 => ?_
  have script1 : ParseInput p (fun x => I x ∨ Inner left 20 x) u1.mem old g data cap bytes :=
    script.rebase adv1.frame.same fun _ => .inl
  have w1 := adv1.world.fix own1 miss1 (script.rebase adv1.frame.same fun _ => id)
  have code1 := code.after adv1.frame (J := fun x => I x ∨ Inner left 20 x) fun _ => .inl
  refine Served.block (w1.next adv1.after script1 (by omega) (by omega) (by omega)) ?_
  rintro t1 ⟨mem1, ready1⟩
  have byte1 : bytes[1]'(by omega) = 0x14 := by subst form; rfl
  -- The push of the commitment.
  refine Served.block (pushAdvance w1 script1 ready1 valid (by omega) (by omega) (by omega)
    (by subst form; exact whole) (token := ⟨0x14, digest⟩) (rest := [0x87])
    (by subst form; exact parsed) (show 1 ≤ (0x14 : UInt8).toNat by decide)
    (show (0x14 : UInt8).toNat ≤ 78 by decide) (by dsimp only; omega)) ?_
  have width : (⟨0x14, digest⟩ : Script.Token).byteSize = 21 := by
    rw [Script.Token.byteSize, size]
    rfl
  rw [width]
  rintro u2 ⟨adv2, right2, -, view2⟩
  have script2 : ParseInput p (fun x => I x ∨ Inner left 20 x) u2.mem old g data cap bytes :=
    script1.rebase adv2.frame.same fun _ => id
  have code2 := code1.after adv2.frame fun _ => id
  refine Served.block (adv2.world.next adv2.after script2 (by omega) (by omega) (by omega)) ?_
  rintro t2 ⟨mem2, ready2⟩
  -- The two operands of OP_EQUAL.
  have place : sliceBase data 1 cap.toNat 0x14 = data + word 2 := by
    have room := script.fits
    rw [sliceBase, ite_eq_right (by decide)]
    exact payloadBase_eq (k := 0) (by omega)
  have first : SliceAt t2.mem (StackPush.slot main d) left 20 20 := by
    rw [mem2]
    refine kept_slice (index_slots apart (n := d + 1) (by omega) _ _) (by omega) ?_
    refine kept_slice adv2.slots (by omega) ?_
    rw [mem1]
    exact kept_slice (index_slots apart (n := d + 1) (by omega) _ _) (by omega) item1
  have second : SliceAt t2.mem (StackPush.slot main (d + 1)) (data + word 2) 20
      (sliceCapacity 1 cap.toNat 0x14) := by
    rw [mem2]
    refine kept_slice (index_slots apart (n := d + 2) (by omega) _ _) (by omega) ?_
    dsimp only at right2
    rwa [place, size] at right2
  have inputs : Span (fun x => I x ∨ Inner left 20 x) (data + word 2) 20 :=
    script1.backing.field 2 20 (by omega)
  have reads : Span p.readable (data + word 2) 20 := by
    have h := (view2 (by dsimp only; omega)).1
    dsimp only at h
    rwa [place, size] at h
  have digests : Span (fun x => I x ∨ Inner left 20 x) left 20 := by
    simpa [word] using inner (I := I) (off := 0) (size := 20) own1.read.1 le_rfl
  have distinct : data + word 2 ≠ left := fun same => by
    have h := own1.apart left (by
      have := (script.backing.field 2 20 (by omega)).2 0 (by decide)
      rwa [show data + word 2 + BitVec.ofNat 64 0 = data + word 2 from BitVec.add_zero _,
        same] at this)
    rw [BitVec.sub_self] at h
    exact absurd h (by decide)
  have grown := adv1.grown.trans adv2.grown
  refine equalStep makes adv2.world ⟨deep.1, deep.2.2⟩ code2 aligned apart script2 ready2 valid
    (by omega) (by decide) (by omega) (by omega) (by subst form; simp [size]) second first
    ⟨digests, own1.read⟩ ⟨inputs, reads⟩ distinct (by have := grown.room; omega)
    fun u3 ptr bit answer adv3 object item3 => ?_
  have same : ∀ x, I x → u3.mem x = m x := fun x mem =>
    (adv3.frame.same x (.inl mem)).trans
      ((adv2.frame.same x (.inl mem)).trans (adv1.frame.same x mem))
  have grown3 := grown.trans adv3.grown
  rw [Nat.add_zero] at grown3
  have frame := w.frame.lifted grown3 same
  have lefts (j : Nat) (hj : j < 20) :
      u2.mem (left + word j) = ((Hash160.hash160 item).getD j 0).toBitVec :=
    (adv2.frame.same _ (digests.2 j hj)).trans (digest1 j hj)
  have rights (j : Nat) (hj : j < 20) :
      u2.mem (data + word 2 + word j) = (digest[j]'(by omega)).toBitVec := by
    have h := script2.contents (2 + j) (by omega)
    rw [show data + word (2 + j) = data + word 2 + word j by
      rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at h
    rw [h]
    congr 1
    subst form
    change (0xa9 :: 0x14 :: (digest ++ [0x87]))[2 + j]'_ = _
    simp only [Nat.add_comm 2 j, List.getElem_cons_succ]
    exact List.getElem_append_left _
  have hashed := Hash160.hash160_length item
  have after := adv3.after.rebase (J := fun x => I x ∨ H.records x)
  refine next u3 ptr bit ?_ ⟨by simpa using after, w.after frame grown3 script, frame,
    grown3, ?_, adv3.saved, fun i hi off fits => ?_⟩ (fun yes => ?_) item3
  · rw [answer]
    refine decide_eq_decide.mpr ⟨fun all => ?_, fun eq j hj => ?_⟩
    · refine List.ext_getElem (by rw [size, hashed]) fun j hj hj' => ?_
      have h := all j (by omega)
      rw [rights j (by omega), lefts j (by omega), List.getD_eq_getElem _ _ hj] at h
      exact (UInt8.toBitVec_inj.mp h).symm
    · rw [rights j hj, lefts j hj, List.getD_eq_getElem _ _ (by omega)]
      simp only [eq]
  · refine (adv1.engine.trans ?_).trans ((adv2.engine.trans ?_).trans adv3.engine)
    · rw [mem1]
      exact index_kept _ _
    · rw [mem2]
      exact index_kept _ _
  · refine (adv3.slots i hi off fits).trans (Eq.trans ?_ ((adv2.slots i (by omega) off fits).trans
      (Eq.trans ?_ (adv1.slots i hi off fits))))
    · rw [mem2]
      exact index_slots apart (n := d) (by omega) _ _ i hi off fits
    · rw [mem1]
      exact index_slots apart (n := d) (by omega) _ _ i hi off fits
  obtain ⟨own, one, miss⟩ := object yes
  exact ⟨{ own with apart := fun x mem => own.apart x (.inl mem) }, one, miss⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
