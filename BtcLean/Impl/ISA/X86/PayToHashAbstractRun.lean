import BtcLean.Impl.ISA.X86.PayToHashAbstract
import BtcLean.Impl.ISA.X86.PayToHashBool
import BtcLean.Impl.ISA.X86.PayToHashCalls
import BtcLean.Impl.ISA.X86.PayToHashImage

/-!
  # btcd's AbstractVerify on x86-64

  Checked claims:
  * Every run removes the Boolean on top of the stack. It returns nil for true
    and a script error for false.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm ptr room : Word}
  {depth d fee n cap : Nat} {I : Word → Prop} {start : Memory} {s : State} {bit : Bool}

/-- What a routine that checks a Boolean returns. -/
def Checked (bit : Bool) (t : State) : Prop :=
  if bit then t.regs 0 = 0 ∧ t.regs 3 = 0 else t.regs 0 = btcdAMD64ErrorITabBase

/-- The room for the script error with its message of `k` bytes. -/
def errorCost (H : GoHeap) (k : Nat) : Nat := H.charge k + H.charge 24

/-- Every run of AbstractVerify removes the Boolean and checks it. -/
theorem abstract_run
    (enter : GoEnter p H depth 32 btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify I start s)
    (calls : Calls p lib H d fee) (image : Image p I start) (deep : 256 + d ≤ depth)
    (r0 : s.regs 0 = record btcdAMD64OpcodesBase 136) (r3 : s.regs 3 = vm)
    (engine : Span p.readable vm 1)
    (items : Items p H ⟨s.regs 4, depth, 32⟩ I s.mem vm main n cap)
    (size : readLE s.mem (vm + 296) 8 = word (n + 1))
    (top : ItemAt p H ⟨s.regs 4, depth, 32⟩ vm s.mem (main + word (24 * n)) ptr room
      (Bool.item bit))
    (heap : errorCost H 21 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Checked bit t ∧ readLE t.mem (vm + 296) 8 = word n ∧
      GoEffect p writerAssert H (s.regs 4) ([(vm + 296, 8)] ++ [(s.regs 4 + 8, 24)])
        (errorCost H 21) s.mem t.mem) s := by
  have user := image.user
  have code := image.code _ (show (btcdAMD64AbstractVerifyBase, btcdAMD64AbstractVerify) ∈ texts by
    simp [texts])
  have pop := image.code _ (show (btcdAMD64PopBoolBase, btcdAMD64PopBool) ∈ texts by simp [texts])
  have nip := image.code _ (show (btcdAMD64NipNBase, btcdAMD64NipN) ∈ texts by simp [texts])
  have join := image.code _ (show (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2) ∈ texts by
    simp [texts])
  have box := image.code _ (show (btcdAMD64ConvTBase, btcdAMD64ConvT) ∈ texts by simp [texts])
  have type := image.data _ (show (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType) ∈
    tables by simp [tables])
  have name := image.data _ (show (btcdAMD64EqualVerifyNameBase, btcdAMD64EqualVerifyName) ∈
    tables by simp [tables])
  have rest := image.data _ (show (btcdAMD64VerifyFailedBase, btcdAMD64VerifyFailed) ∈
    tables by simp [tables])
  have held := enter.frame.held
  have upper : Abstract.layout.top ≤ 72 + 32 := by decide
  have fits : 72 + (184 + d) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Abstract.layout) (d := 184 + d)
    (rs := [(vm + 296, 8)]) enter fits (by decide)
  have items : Items p H ⟨sp, 184 + d, Abstract.layout.top⟩ I s.mem vm main n cap := by
    subst down
    exact items.within (k := 72) enter.frame fits upper
  have top : ItemAt p H ⟨sp, 184 + d, Abstract.layout.top⟩ vm s.mem (main + word (24 * n)) ptr
      room (Bool.item bit) := by
    subst down
    exact top.callee (k := 72) held fits upper
  have some' : 8 ≤ 184 + d := by omega
  have inner : 8 + 176 ≤ 184 + d := by omega
  refine .block (Abstract.enter b.kept code user some' run r0 r3 rfl (user.read engine))
    fun t ⟨m, k, at1, t0⟩ => ?_
  have b := b.turn k
  have ⟨items1, size1⟩ := items.kept k
  have ⟨items2, size2⟩ := items_enter (d := 176) (top := 16) items1 k at1 inner (by decide)
  refine .block (Bool.popBool_run (bit := bit) (at1.enter b.kept.frame pop inner (by decide)
    (by decide)) pop nip user (by decide) t0 items2 (size2.trans (size1.trans size))
    ((top.kept k).enter k at1 inner (by decide))) fun t ⟨back, answer, nil, count, effect⟩ => ?_
  have ⟨e, b⟩ := b.visit (qs := [(vm + 296, 8)]) at1 some' effect (fun q mem => mem)
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact items1.count)
    (of_decide_eq_true rfl) (by decide)
  have run := at1.back back
  cases bit with
  | true =>
    refine .block (Abstract.pass b.kept code user enter.canonical run answer nil)
      fun u ⟨run, u0, u3, same⟩ => ?_
    rw [← same] at b count
    have ⟨back, effect⟩ := close (b.weaken (Nat.zero_le (errorCost H 21))) run
    exact .done ⟨back, ⟨u0, u3⟩, count, effect⟩
  | false =>
    have place : record btcdAMD64OpcodesBase 136 =
        btcdAMD64OpcodesBase + BitVec.ofNat 64 (136 * 32) := by decide
    have row := image.opcodes.records.field (136 * 32) 32 (by decide)
    rw [← place] at row
    have now (off : Nat) (le : off + 8 ≤ 32) := b.kept.frame.read
      ((row.field off 8 le).mono fun _ h => h.2)
    have access (off : Nat) (le : off + 8 ≤ 32) := user.read
      ((row.field off 8 le).mono fun _ h => h.1)
    have left := b.effect.grown.room
    unfold errorCost at heap
    refine .block (Abstract.message b.kept code user some' run answer nil
      ⟨access 8 (by decide), (now 8 (by decide)).trans image.named.1⟩
      ⟨access 16 (by decide), (now 16 (by decide)).trans image.named.2⟩)
      fun u ⟨at2, u0, u3, u1, u7, u6⟩ => ?_
    refine concat_call calls.concats b.kept at2 join (by omega) (by decide) u0 u3
      (show _ = 14 by rw [u1]; rfl) u7 (show _ = 7 by rw [u6]; rfl) name.1 rest.1
      (by change 0 + H.charge 21 ≤ _; omega) (of_decide_eq_true rfl) (by decide)
      fun v run k1 => ?_
    refine .block (Abstract.fill k1 code user some' run rfl rfl) fun w ⟨m1, k2, at3, w0, w3⟩ => ?_
    have error : Spend.ErrorAt m1 (sp + word 40) (s.regs 1) (v.regs 0) (v.regs 3) :=
      ⟨known% k2 40 8 (s.regs 1), by rw [BitVec.add_assoc]; exact known% k2 48 8 (v.regs 0),
        by rw [BitVec.add_assoc]; exact known% k2 56 8 (v.regs 3)⟩
    refine k2.box calls.boxes at3 box (by omega) (by decide) type w0 w3 (by decide) (by decide)
      error (by change 0 + H.charge 21 + H.charge 24 ≤ _; omega) (of_decide_eq_true rfl)
      (by decide) fun x run k3 _ => ?_
    refine .block (Abstract.fail k3 (by field_mem) code user enter.canonical run)
      fun y ⟨run, y0, _, same⟩ => ?_
    have count := (k3.word (.owned (items1.count.after e.grown))).trans count
    have b := b.turn k3
    rw [← same] at b count
    have ⟨back, effect⟩ := close (b.weaken (more := errorCost H 21) (by
      unfold errorCost; change 0 + (0 + H.charge 21 + H.charge 24) ≤ _; omega)) run
    exact .done ⟨back, y0, count, effect⟩

end BtcLean.Impl.ISA.X86.PayToHash
