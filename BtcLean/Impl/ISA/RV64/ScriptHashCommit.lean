import BtcLean.Impl.ISA.RV64.ScriptHashCommitted
import BtcLean.Impl.ISA.RV64.ScriptHashSteps
import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Script.Spend.ScriptPathSpend

/-!
  # OP_HASH160 and the push of a commitment on RV64

  Checked claims:
  * Every run of both opcodes comes to the next opcode with the digest and the
    commitment on the stack.
  * The two byte strings are equal exactly when the item hashes to the
    commitment.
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
  {m : Memory} {old g vm pair main ra data cap index value vcap : Word}
  {bytes digest item rest : List UInt8} {step : State} {depth pos d e fee n ordinal count : Nat}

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

/-- From OP_HASH160, every run gets to the opcode after the push. -/
theorem commitRun (make : CreatesHash p lib H) (hash : Hashes160 p lib H e fee)
    (w : World p H I m old g vm pair main depth) (deep : 432 ≤ depth ∧ 288 + e ≤ depth)
    (code : Handlers p I m) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (size : digest.length = 20)
    (script : ParseInput p I m old g data cap bytes)
    (form : bytes.drop pos = 0xa9 :: 0x14 :: (digest ++ rest)) (more : rest ≠ [])
    (whole : Spend.Parses (bytes.drop pos))
    (ready : PushReady (Wide H I old) m old vm main ra g data index bytes pos
      cap.toNat (d + 1) ordinal count step)
    (valid : ScriptIndex index) (small : bytes.length ≤ 10000) (limit : count < 201)
    (bound : d + 2 ≤ 1000)
    (elem : SliceAt step.mem (StackPush.slot main d) value (word item.length) vcap)
    (input : Span I value item.length ∧ Span p.readable value item.length)
    (contents : ∀ i (hi : i < item.length), m (value + word i) = item[i].toBitVec)
    (fits : item.length ≤ vcap.toNat ∧ vcap.toNat < 2 ^ 63) (short : item.length < 2 ^ 61)
    (room : H.charge 20 + fee ≤ H.room m)
    (next : ∀ t heap left, Committed p H I m step.mem heap old g vm pair main ra data cap index left
        (data + word (pos + 2)) (sliceCapacity (pos + 1) cap.toNat 0x14) bytes depth (pos + 22) d
        (ordinal + 2) (count + 1) (H.charge 20 + fee) (Hash160.hash160 item = digest) t →
      Served p lib post t) :
    Served p lib post step := by
  have total : bytes.length = pos + 22 + rest.length := by
    have := congrArg List.length form
    simp only [List.length_drop, List.length_cons, List.length_append, size] at this
    omega
  have some_ : 0 < rest.length := List.length_pos_iff.mpr more
  have at_ (i : Nat) (lt : pos + i < bytes.length) :
      bytes[pos + i] = (0xa9 :: 0x14 :: (digest ++ rest))[i]'(by
        rw [← form, List.length_drop]; omega) := by
    simp only [← form, List.getElem_drop]
  have parsed : Script.Token.read 0x14 (digest ++ rest) = some (⟨0x14, digest⟩, rest) := by
    have h := Script.Token.read_pushEncoding (data := digest) (by omega) rest
    rwa [size] at h
  have after1 : bytes.drop (pos + 1) = 0x14 :: (digest ++ rest) := by
    rw [← List.drop_drop, form]
    rfl
  have after2 : bytes.drop (pos + 1 + 1) = digest ++ rest := by
    rw [← List.drop_drop, after1]
    rfl
  have whole1 : Spend.Parses (bytes.drop (pos + 1)) := by
    rw [form] at whole
    obtain ⟨token, tail, read, ok⟩ := (Spend.parses_cons ..).mp whole
    rw [Script.Interpreter.Token.read_of_lt (by decide)] at read
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    rwa [after1]
  have byte0 : bytes[pos]'(by omega) = 169 := at_ 0 (by omega)
  have byte1 : bytes[pos + 1]'(by omega) = 0x14 := at_ 1 (by omega)
  -- OP_HASH160.
  refine hashStep make hash w deep code aligned apart script ready valid (by omega)
    limit small (by omega) byte0 elem input contents fits short room
    fun u1 left adv1 own1 miss1 digest1 item1 => ?_
  have script1 : ParseInput p (fun x => I x ∨ Inner left 20 x) u1.mem old g data cap bytes :=
    script.rebase adv1.frame.same fun _ => .inl
  have w1 := adv1.world.fix own1 miss1 (script.rebase adv1.frame.same fun _ => id)
  refine Served.block (w1.next adv1.after script1 small (by omega) (by omega)) ?_
  rintro t1 ⟨mem1, ready1⟩
  -- The push of the commitment.
  refine Served.block (pushAdvance w1 script1 ready1 valid (by omega) small (by omega)
    whole1 (token := ⟨0x14, digest⟩) (rest := rest)
    (by rw [byte1, after2]; exact parsed) (show 1 ≤ (0x14 : UInt8).toNat by decide)
    (show (0x14 : UInt8).toNat ≤ 78 by decide) (by dsimp only; omega)) ?_
  have width : (⟨0x14, digest⟩ : Script.Token).byteSize = 21 := by
    rw [Script.Token.byteSize, size]
    rfl
  rw [width]
  rintro u2 ⟨adv2, right2, -, view2⟩
  have script2 : ParseInput p (fun x => I x ∨ Inner left 20 x) u2.mem old g data cap bytes :=
    script1.rebase adv2.frame.same fun _ => id
  refine Served.block (adv2.world.next adv2.after script2 small (by omega) (by omega)) ?_
  rintro t2 ⟨mem2, ready2⟩
  have place : sliceBase data (pos + 1) cap.toNat 0x14 = data + word (pos + 2) := by
    have room := script.fits
    rw [sliceBase, ite_eq_right (by decide)]
    exact payloadBase_eq (k := 0) (by omega)
  have first : SliceAt t2.mem (StackPush.slot main d) left 20 20 := by
    rw [mem2]
    refine kept_slice (index_slots apart (n := d + 1) (by omega) _ _) (by omega) ?_
    refine kept_slice adv2.slots (by omega) ?_
    rw [mem1]
    exact kept_slice (index_slots apart (n := d + 1) (by omega) _ _) (by omega) item1
  have second : SliceAt t2.mem (StackPush.slot main (d + 1)) (data + word (pos + 2)) 20
      (sliceCapacity (pos + 1) cap.toNat 0x14) := by
    rw [mem2]
    refine kept_slice (index_slots apart (n := d + 2) (by omega) _ _) (by omega) ?_
    dsimp only at right2
    rwa [place, size] at right2
  have reads : Span p.readable (data + word (pos + 2)) 20 := by
    have h := (view2 (by dsimp only; omega)).1
    dsimp only at h
    rwa [place, size] at h
  have digests : Span (fun x => I x ∨ Inner left 20 x) left 20 := by
    simpa [word] using inner (I := I) (off := 0) (size := 20) own1.read.1 le_rfl
  have distinct : data + word (pos + 2) ≠ left := fun same => by
    have h := own1.apart left (by
      have := (script.backing.field (pos + 2) 20 (by omega)).2 0 (by decide)
      rwa [show data + BitVec.ofNat 64 (pos + 2) + BitVec.ofNat 64 0 = data + word (pos + 2) from
        BitVec.add_zero _, same] at this)
    rw [BitVec.sub_self] at h
    exact absurd h (by decide)
  have grown := adv1.grown.trans adv2.grown
  rw [Nat.add_zero] at grown
  have same : ∀ x, I x → u2.mem x = m x := fun x mem =>
    (adv2.frame.same x (.inl mem)).trans (adv1.frame.same x mem)
  have lefts (j : Nat) (hj : j < 20) :
      u2.mem (left + word j) = ((Hash160.hash160 item).getD j 0).toBitVec :=
    (adv2.frame.same _ (digests.2 j hj)).trans (digest1 j hj)
  have rights (j : Nat) (hj : j < 20) :
      u2.mem (data + word (pos + 2) + word j) = (digest[j]'(by omega)).toBitVec := by
    have h := script2.contents (pos + 2 + j) (by omega)
    rw [show data + word (pos + 2 + j) = data + word (pos + 2) + word j by
      rw [word, word, word, BitVec.ofNat_add (pos + 2) j, BitVec.add_assoc]] at h
    rw [h]
    congr 1
    have h := at_ (2 + j) (by omega)
    simp only [← Nat.add_assoc] at h
    rw [h]
    simp only [Nat.add_comm 2 j, List.getElem_cons_succ]
    exact List.getElem_append_left _
  have hashed := Hash160.hash160_length item
  refine next t2 u2.mem left {
    world := adv2.world
    script := script2
    ready := ready2
    frame := w.frame.lifted grown same
    grown := grown
    engine := (adv1.engine.trans ?_).trans (adv2.engine.trans ?_)
    slots := fun i hi off fits => ?_
    first := first
    second := second
    lefts := ⟨digests, own1.read⟩
    rights := ⟨script1.backing.field (pos + 2) 20 (by omega), reads⟩
    distinct := distinct
    answer := ⟨fun all => ?_, fun eq j hj => ?_⟩ }
  · rw [mem1]
    exact index_kept _ _
  · rw [mem2]
    exact index_kept _ _
  · refine Eq.trans ?_ ((adv2.slots i (by omega) off fits).trans
      (Eq.trans ?_ (adv1.slots i hi off fits)))
    · rw [mem2]
      exact index_slots apart (n := d) (by omega) _ _ i hi off fits
    · rw [mem1]
      exact index_slots apart (n := d) (by omega) _ _ i hi off fits
  · refine List.ext_getElem (by rw [size, hashed]) fun j hj hj' => ?_
    have h := all j (by omega)
    rw [rights j (by omega), lefts j (by omega), List.getD_eq_getElem _ _ hj] at h
    exact (UInt8.toBitVec_inj.mp h).symm
  · rw [rights j hj, lefts j hj, List.getD_eq_getElem _ _ (by omega)]
    simp only [eq]

end BtcLean.Impl.ISA.RV64.ScriptHash
