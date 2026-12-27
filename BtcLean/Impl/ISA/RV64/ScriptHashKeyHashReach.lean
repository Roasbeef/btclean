import BtcLean.Impl.ISA.RV64.ScriptHashAtSign
import BtcLean.Impl.ISA.RV64.ScriptHashCommit
import BtcLean.Impl.ISA.RV64.ScriptHashDup
import BtcLean.Impl.ISA.RV64.ScriptHashEntered
import BtcLean.Impl.ISA.RV64.ScriptHashServices
import BtcLean.Impl.ISA.RV64.ScriptHashVerify
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The first four opcodes of a key-hash script on RV64

  Checked claims:
  * From the first opcode of `OP_DUP OP_HASH160 <hash> OP_EQUALVERIFY
    OP_CHECKSIG` as the third script of the engine, every run gets to
    OP_CHECKSIG if the key hashes to the commitment. Otherwise it returns to
    the caller of Execute with an error.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {I : Word → Prop}
  {m heap : Memory} {old g vm arr main ra data cap q sigPtr keyPtr : Word}
  {bytes sig key inner : List UInt8} {t : State}
  {depth d e k fee e' fee' rest sigCap keyCap : Nat}

/-- What the caller of Execute sees after an error. -/
def Refused (I : Word → Prop) (m : Memory) (old g ra : Word) (u : State) : Prop :=
  u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧ u.regs 10 ≠ 0 ∧ ∀ x, I x → u.mem x = m x

/-- Every run gets to OP_CHECKSIG or returns an error. -/
theorem keyHashReach (services : Services p lib H S V E e fee e' fee' k)
    (concats : Concats p lib H) (deep : 480 ≤ depth ∧ 288 + e ≤ depth ∧ 344 + k ≤ depth)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (at_ : Entered p H I m heap old g vm arr main ra data cap q bytes depth (d + 2) t)
    (handlers : Handlers p I m) (verify : VerifyCode p I m)
    (dup : Linked p I m (btcdRV64DupNBase, btcdRV64DupN))
    (redeem : ParseInput p I m old g data cap bytes)
    (lock : bytes = Script.payToPubKeyHashScript inner) (size : inner.length = 20)
    (bound : d + 4 ≤ 1000)
    (sigItem : NewEngine.SliceAt m (q + word (24 * d)) sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (q + word (24 * (d + 1))) keyPtr (word key.length) (word keyCap))
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (caps : key.length ≤ keyCap ∧ keyCap < 2 ^ 63) (short : key.length ≤ 520)
    (room : H.charge 20 + fee + (H.charge 1 + H.charge 21 + H.charge 24) + rest ≤ H.room heap)
    (even : ra &&& ~~~1 = ra) :
    Served p lib (fun u => (Hash160.hash160 key = inner ∧ ∃ J heap' ordinal count,
        AtSign p H I J m heap' old g vm arr main ra data cap bytes sig key
          ⟨keyPtr, keyCap, sigPtr, sigCap⟩ depth d ordinal count rest u) ∨
      Hash160.hash160 key ≠ inner ∧ Refused I m old g ra u) t := by
  have form := lock.trans (Spend.keyHashEncoding size)
  have total : bytes.length = 25 := by simp [form, size]
  have byte (i : Nat) (lt : i < bytes.length) : bytes[i] =
      (118 :: 169 :: 20 :: (inner ++ [136, 172]))[i]'(by rwa [← form]) := by
    simp only [form]
  have valid : ScriptIndex 2 := by
    unfold ScriptIndex
    decide
  have keyNat : (word keyCap).toNat = keyCap := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have w := at_.world
  have wide : ∀ x, I x → I x ∨ Inner arr 96 x := fun _ => .inl
  have script := redeem.rebase (J := fun x => I x ∨ Inner arr 96 x) at_.frame.same wide
  have code0 := handlers.after at_.frame wide
  have dup0 : Linked p (fun x => I x ∨ Inner arr 96 x) heap (btcdRV64DupNBase, btcdRV64DupN) :=
    ⟨dup.1, dup.2.1.mono wide, dup.now at_.frame⟩
  have saved {i : Nat} {x y z : Word} (hi : i < d + 2)
      (h : NewEngine.SliceAt m (q + word (24 * i)) x y z) :
      NewEngine.SliceAt t.mem (StackPush.slot main i) x y z := by
    have s0 := at_.items i hi 0 (by simp)
    have s8 := at_.items i hi 8 (by simp)
    have s16 := at_.items i hi 16 (by simp)
    exact ⟨s0.trans h.1, s8.trans h.2.1, s16.trans h.2.2⟩
  have sig0 := saved (by omega) sigItem
  have key0 := saved (by omega) keyItem
  -- OP_DUP.
  refine Served.block (dupStep w script dup0 code0.barrier.1 apart at_.ready valid (by omega)
    (by decide) (by omega) (by omega) (byte 0 (by omega)) key0 ⟨keyRead.1.mono wide, keyRead.2.1⟩
    (fun i hi => (at_.frame.same _ (keyRead.1.2 i hi)).trans (keyRead.2.2 i hi))
    (by rw [keyNat]; exact caps)) ?_
  rintro u1 ⟨adv1, top1⟩
  have script1 := script.rebase (J := fun x => I x ∨ Inner arr 96 x) adv1.frame.same fun _ => id
  refine Served.block (adv1.world.next adv1.after script1 (by omega) (by omega) (by omega)) ?_
  rintro t1 ⟨mem1, ready1⟩
  have slots1 : PriorSlots main (d + 3) u1.mem t1.mem := by
    rw [mem1]
    exact index_slots apart (by omega) _ _
  have same1 (x : Word) (mem : I x) : u1.mem x = m x :=
    (adv1.frame.same x (.inl mem)).trans (at_.frame.same x mem)
  have room1 := adv1.grown.room
  -- OP_HASH160 and the commitment.
  refine commitRun (item := key) (digest := inner) (rest := [136, 172]) services.make
    services.hash adv1.world ⟨by omega, deep.2.1⟩ (code0.after adv1.frame fun _ => id) aligned apart
    size script1 (by rw [form]; rfl) (by simp) ?_ ready1 valid (by omega) (by decide) (by omega)
    (kept_slice slots1 (by omega) top1) ⟨keyRead.1.mono wide, keyRead.2.1⟩
    (fun i hi => (same1 _ (keyRead.1.2 i hi)).trans (keyRead.2.2 i hi))
    (by rw [keyNat]; exact caps) (by omega) (by omega) fun t2 heap2 left at2 => ?_
  · have whole : Spend.Parses (118 :: 169 :: 20 :: (inner ++ [136, 172])) :=
      form ▸ script.valid
    obtain ⟨token, tail, read, ok⟩ := (Spend.parses_cons ..).mp whole
    rw [Script.Interpreter.Token.read_of_lt (by decide)] at read
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    rw [form]
    exact ok
  have same2 (x : Word) (mem : I x) : heap2 x = m x :=
    (at2.frame.same x (.inl mem)).trans (same1 x mem)
  have wide2 : ∀ x, I x ∨ Inner arr 96 x → (I x ∨ Inner arr 96 x) ∨ Inner left 20 x :=
    fun _ => .inl
  have byte23 : bytes[23]'(by omega) = 136 := by
    rw [byte 23 (by omega)]
    simp [size]
  have byte24 : bytes[24]'(by omega) = 172 := by
    rw [byte 24 (by omega)]
    simp [size]
  have room2 := at2.grown.room
  have code2 := (code0.after adv1.frame fun _ => id).after at2.frame wide2
  have verify2 := ((verify.after at_.frame wide).after adv1.frame fun _ => id).after at2.frame wide2
  -- OP_EQUALVERIFY.
  refine equalVerifyStep services.makes concats services.boxes at2.world ⟨by omega, deep.2.2⟩ code2
    verify2 aligned apart at2.script at2.ready valid (by omega) (by decide) (by omega) (by omega)
    byte23 at2.second at2.first at2.lefts at2.rights at2.distinct (by omega) even
    (fun u wrong pc sp g' tag kept => ?_) fun u3 right adv3 => ?_
  · have wrong : Hash160.hash160 key ≠ inner := fun eq => wrong (at2.answer.mpr eq)
    exact .done (.inr ⟨wrong, pc, sp, g', by rw [tag]; decide, fun x mem =>
      (kept x (.inl (.inl mem))).trans (same2 x mem)⟩)
  have right : Hash160.hash160 key = inner := at2.answer.mp right
  have script3 := at2.script.rebase (J := fun x => (I x ∨ Inner arr 96 x) ∨ Inner left 20 x)
    adv3.frame.same fun _ => id
  refine Served.block (adv3.world.next adv3.after script3 (by omega) (by omega) (by omega)) ?_
  rintro t3 ⟨mem3, ready3⟩
  have slots3 : PriorSlots main (d + 2) t.mem t3.mem := fun i hi off fits => by
    have last : PriorSlots main (d + 2) u3.mem t3.mem := by
      rw [mem3]
      exact index_slots apart (by omega) _ _
    exact (last i hi off fits).trans ((adv3.slots i hi off fits).trans
      ((at2.slots i hi off fits).trans ((slots1 i (by omega) off fits).trans
        (adv1.slots i hi off fits))))
  have same3 (x : Word) (mem : I x) : u3.mem x = m x :=
    (adv3.frame.same x (.inl (.inl mem))).trans (same2 x mem)
  have all : ∀ x, I x → (I x ∨ Inner arr 96 x) ∨ Inner left 20 x := fun _ => .inl ∘ .inl
  have kept3 : EngineKept vm t.mem t3.mem := by
    refine (adv1.engine.trans ?_).trans ((at2.engine.trans adv3.engine).trans ?_)
    · rw [mem1]
      exact index_kept _ _
    · rw [mem3]
      exact index_kept _ _
  have field (off n : Nat) (fits : off + n ≤ 104 ∨ 384 ≤ off ∧ off + n ≤ 440) :
      readLE t3.mem (vm + word off) n = readLE m (vm + word off) n :=
    (kept3 off n (by omega) (by omega) (by omega) (by omega)).trans
      (at_.fields off n (by omega) (by omega) (by omega) (by omega))
  have listed : Span (fun x => I x ∨ Inner arr 96 x) arr 96 :=
    ⟨at_.list.1.1, fun i hi => .inr (by
      rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)⟩
  have record : NewEngine.SliceAt u3.mem (arr + 48) data (word bytes.length) cap := by
    have h := at_.list.2.2
    have r (off : Nat) (fits : off + 8 ≤ 96) :
        readLE u3.mem (arr + word off) 8 = readLE heap (arr + word off) 8 :=
      (adv3.frame.read ((listed.field off 8 fits).mono wide2)).trans
        ((at2.frame.read (listed.field off 8 fits)).trans
          (adv1.frame.read (listed.field off 8 fits)))
    have r0 := r 48 (by decide)
    have r1 := r 56 (by decide)
    have r2 := r 64 (by decide)
    simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    exact ⟨r0.trans h.1, r1.trans h.2.1, r2.trans h.2.2⟩
  have room3 := adv3.grown.room
  have frame3 := at_.frame.lifted (adv1.grown.trans (at2.grown.trans adv3.grown)) fun x mem =>
    (same3 x mem).trans (at_.frame.same x mem).symm
  exact .done (.inl ⟨right, _, _, _, _, all, frame3, adv3.world, script3, ready3, by decide, field,
    ⟨(kept3 128 8 (by decide) (by decide) (by decide) (by decide)).trans at_.scripts.1,
      (kept3 136 8 (by decide) (by decide) (by decide) (by decide)).trans at_.scripts.2.1,
      (kept3 168 8 (by decide) (by decide) (by decide) (by decide)).trans at_.scripts.2.2⟩,
    ⟨listed.mono wide2, at_.list.1, at_.list.2.1, record⟩, kept_slice slots3 (by omega) key0,
    kept_slice slots3 (by omega) sig0, by omega⟩)

end BtcLean.Impl.ISA.RV64.ScriptHash
