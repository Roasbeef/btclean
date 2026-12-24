import BtcLean.Impl.ISA.GoObjects
import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.X86.CloneBlocks
import BtcLean.Impl.ISA.X86.CloneNeeds

/-!
  # The first allocations of shallowCopyTx on x86-64

  Checked claims:
  * The routine allocates both tables and the array of input records. It owns
    them, and the header of the copy describes the tables.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend.TxRead (count Spans)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx a : Word}
  {depth d n : Nat} {I : Word → Prop} {start m : Memory} {version time : BitVec 32} {s : State}

/-- A length word is the encoding of the length. -/
theorem count_word (m : Memory) (a : Word) : readLE m (a + 8) 8 = word (count m a) := by
  rw [count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The return addresses in the routine are canonical. -/
theorem canonical {k : Nat} (small : k ≤ 947) : (here + word k).toNat < 2 ^ 47 := by
  have base : here.toNat = 0x798560 := by decide
  rw [BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
  omega

/-- The first three allocations. -/
theorem tables (needs : Needs p lib H d I start) (deep : 8 + d ≤ depth)
    (h : Kept p H layout sp g depth I start s.mem [(232, 8, link)] 0 s.mem)
    (run : Runs here (sp + word 232) g s) (ptr : s.regs 0 = tx)
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ s.mem) s.mem tx)
    (first : readLE s.mem tx 4 = version.zeroExtend 64)
    (last : readLE s.mem (tx + 56) 4 = time.zeroExtend 64)
    (room : H.charge (8 * count s.mem (tx + 8)) + H.charge (8 * count s.mem (tx + 32)) +
      H.charge (96 * count s.mem (tx + 8)) ≤ H.room s.mem) :
    Served p lib (fun t => ∃ ins outs, Runs (here + 266) sp g t ∧
      Kept p H layout sp g depth I start s.mem
        ((32, 8, word (count s.mem (tx + 8))) :: header ins outs (count s.mem (tx + 8))
          (count s.mem (tx + 32)) version time ++ args link tx)
        (H.charge (8 * count s.mem (tx + 8)) + H.charge (8 * count s.mem (tx + 32)) +
          H.charge (96 * count s.mem (tx + 8))) t.mem ∧
      GoObjects p H ⟨sp, depth, layout.top⟩ I [(ins, 8 * count s.mem (tx + 8)),
        (outs, 8 * count s.mem (tx + 32)), (t.regs 0, 96 * count s.mem (tx + 8))] s.mem t.mem)
      s := by
  have head := Reads.source spans.header
  have numIn : readLE s.mem (tx + 16) 8 = word (count s.mem (tx + 8)) := by
    rw [← count_word, BitVec.add_assoc]
    rfl
  have numOut : readLE s.mem (tx + 40) 8 = word (count s.mem (tx + 32)) := by
    rw [← count_word, BitVec.add_assoc]
    rfl
  have few := spans.ins.1
  have few' := spans.outs.1
  refine .block (Clone.first h needs.code needs.user (by omega) run ptr head numIn)
    fun t ⟨q, k, at_, kind, len, cap⟩ => ?_
  refine Kept.slice (k := .inputPointer) needs.slices k at_ needs.make deep
    (canonical (k := 82) (by decide)) (needs.types _ (by simp)) kind len cap le_rfl (by omega)
    (by change 0 + H.charge (8 * _) ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun t1 run k1 own1 fresh1 => ?_
  change Kept p H layout sp g depth I start s.mem _ (0 + H.charge (8 * _)) _ at k1
  change GoOwned p H _ I _ (8 * _) _ at own1
  have objects := (GoObjects.none (p := p) (a := ⟨sp, depth, layout.top⟩) (I := I)).add .refl
    k1.effect.grown own1 fresh1.free
  have grown := k1.effect.grown.room
  refine Served.block (second k1.rebase needs.code needs.user (by omega) run rfl (k1.source head)
    ((k1.load head 40 8 (by decide)).trans numOut)) fun u ⟨q, k, at_, kind, len, cap⟩ => ?_
  refine Kept.slice (k := .outputPointer) needs.slices k at_ needs.make deep
    (canonical (k := 122) (by decide)) (needs.types _ (by simp)) kind len cap le_rfl (by omega)
    (by change 0 + H.charge (8 * _) ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun t2 run k2 own2 fresh2 => ?_
  change Kept p H layout sp g depth I start t1.mem _ (0 + H.charge (8 * _)) _ at k2
  change GoOwned p H _ I _ (8 * _) _ at own2
  have objects := objects.add k1.effect.grown k2.effect.grown own2 fresh2.free
  have k2 := k1.join k2
  have grown := k2.effect.grown.room
  refine Served.block (third (version := version) k2.rebase needs.code needs.user (by omega) run
    rfl (k2.source head) ((k2.load head 16 8 (by decide)).trans numIn)
    (by
      have same := k2.load head 0 4 (by decide)
      rw [BitVec.add_zero] at same
      exact same.trans first)
    ((k2.load head 56 4 (by decide)).trans last)) fun u ⟨q, k, at_, kind, len, cap⟩ => ?_
  refine Kept.slice (k := .input) needs.slices k at_ needs.make deep
    (canonical (k := 266) (by decide)) (needs.types _ (by simp)) kind len cap le_rfl (by omega)
    (by change 0 + H.charge (96 * _) ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun t3 run k3 own3 fresh3 => ?_
  change Kept p H layout sp g depth I start t2.mem _ (0 + H.charge (96 * _)) _ at k3
  change GoOwned p H _ I _ (96 * _) _ at own3
  exact .done ⟨_, _, run, (k2.join k3).weaken (by omega),
    objects.add k2.effect.grown k3.effect.grown own3 fresh3.free⟩

end BtcLean.Impl.ISA.X86.Clone
