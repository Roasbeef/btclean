import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.RV64.MultisigAsks
import BtcLean.Impl.ISA.RV64.MultisigBegin
import BtcLean.Impl.ISA.RV64.MultisigBlamed
import BtcLean.Impl.ISA.RV64.MultisigFiling
import BtcLean.Impl.ISA.RV64.MultisigKeys
import BtcLean.Impl.ISA.RV64.MultisigTaking
import BtcLean.Impl.ISA.RV64.MultisigTests

/-!
  # btcd's RV64 opcodeCheckMultiSig refuses its operands

  The Script rule fails if one of the two counts is not a number in its range,
  if there are too many operations, and if the stack is too short. The opcode
  learns this at five places.

  Checked claims:
  * At each of these places the opcode returns an error that is not nil.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script.Interpreter (readNumber)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Stock)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I J : Word → Prop}
  {sp keys sigs table : Word} {depth room i : Nat} {c : Call} {cur : SigParse.Cursor}
  {e cost : Nat} {flags : Script.Flags} {script : List UInt8} {start : Memory}
  {recs : List Word} {front rest items : List Item} {s : State}

/-- The top of the stack is no number that satisfies `good`. -/
def Bad (good : Int → Prop) : List Item → Prop
  | [] => True
  | x :: _ => ∀ n, readNumber x.bytes = .ok n → ¬good n

/-- PopInt has returned an error or a bad number. -/
theorem Bad.popped {good : Int → Prop} (bad : Bad good rest) {G : Handler.Ground} {value err : Word}
    {heap : Memory} (h : RV64.Popped G rest value err heap) :
    err ≠ 0 ∨ err = 0 ∧ ∃ n, value = BitVec.ofInt 64 n ∧ n.natAbs < 2 ^ 31 ∧ ¬good n := by
  rcases rest with _ | ⟨x, rest⟩
  · exact .inl h
  unfold RV64.Popped at h
  dsimp only at h
  cases eq : readNumber x.bytes with
  | error _ => rw [eq] at h; exact .inl h
  | ok n =>
    rw [eq] at h
    exact .inr ⟨h.2.1, n, h.1, Handler.read_small eq, bad n eq⟩

/-- PopInt fails for the number of keys, or the number is out of range, or it is
too large for the number of operations. -/
theorem Paused.refuses
    (h : Paused p H J sp depth c start items.length c.ops 0 [(600, c.outer)] s.mem)
    (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start items)
    (code : PopCode (c.ground p H I start) lib) (boxes : Boxes p lib H)
    (bad : Bad (fun n => 0 ≤ n ∧ n ≤ 20 ∧ c.ops + n ≤ 201) items)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase) (back : s.regs 1 = c.back)
    (stack : s.regs 2 = sp + 600) (thread : s.regs 27 = c.thread) (self : s.regs 14 = c.vm)
    (room : H.charge 24 + H.charge 24 ≤ H.room start) :
    Served p lib (Failed p H J sp depth c start (H.charge 24 + H.charge 24)) s := by
  have counted := frame.ops
  refine .block (h.opens env frame pc back stack thread self)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, t10, paused1⟩ => ?_
  refine paused1.asks (front := []) env frame stock code rfl (by omega) pc1 link1 (by decide) sp1
    g1 t10 fun r2 m2 d sp2 g2 paused2 popped => ?_
  rw [Nat.zero_add] at paused2
  have seat := env.seat paused2.frame frame
  rcases bad.popped popped with failed | ⟨fine, n, value, small, no⟩
  · refine .block (total_failed (r := r2) seat failed) fun t eq => ?_
    subst eq
    exact (paused2.hand env frame hands_total failed sp2 g2 rfl rfl).mono fun t done =>
      done.raise (Nat.le_add_right _ _)
  by_cases far : n < 0 ∨ 20 < n
  · refine .block (total_refused (r := r2) seat sp2 fine value small far)
      fun ⟨_, r3, m3⟩ ⟨⟨at_, link, site, pc3⟩, sp3, g3, mem3⟩ => ?_
    dsimp only at pc3 sp3 g3 mem3
    subst pc3 mem3
    exact paused2.blame env frame boxes site sp3 (g3.trans g2) rfl rfl room
  have few : (BitVec.ofInt 64 n).toNat = n.toNat := by
    rw [BitVec.toNat_ofInt]
    omega
  have ops : (word c.ops).toNat = c.ops := word_nat (by omega)
  refine .block (ops_refused (r := r2) seat sp2 value fine (by omega) (paused2.words.get rfl)
    paused2.count (by rw [ops, few]; omega) (by omega) (env.update (off := 376) (by decide) rfl))
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, mem3⟩ => ?_
  dsimp only at pc3 sp3 g3 mem3
  subst pc3
  rw [word_self (word c.ops + BitVec.ofInt 64 n)] at mem3
  have paused3 := paused2.counted env frame rfl (ops' := (word c.ops + BitVec.ofInt 64 n).toNat)
  rw [← mem3] at paused3
  exact paused3.blame env frame boxes blame_ops sp3 (g3.trans g2) rfl rfl room

/-- The stack has fewer items than keys. -/
theorem Taking.lacks (at_ : Taking p H J sp depth c start table room cost 0 i s)
    (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start items)
    (code : PopCode (c.ground p H I start) lib) (lt : i < c.keys.length)
    (enough : cost + H.charge 24 ≤ H.room start) :
    Served p lib (Failed p H J sp depth c start (cost + H.charge 24)) s := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, r12⟩, paused, -⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 r12 paused
  subst pc
  have limit := frame.counts
  refine .block (askKey (r := r) (env.seat paused.frame frame) stack r8 r6
    (by rw [word_int (by omega), word_int (by omega)]; omega) (paused.words.get rfl))
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, t10, t11, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 t10 t11 mem1
  rw [r9, r10, r12] at mem1
  obtain ⟨paused1, -⟩ := paused.puts (n := 520)
    (q := (184, word i) :: (328, table) :: (248, word i) :: (192, word room) :: fixedWords c)
    frame mem1 rfl (by decide) rfl
  refine paused1.lacks frame stock code rfl enough pc1 link1 (by decide) sp1
    (g1.trans thread) t10 t11 fun r2 m2 sp2 g2 failed paused2 => ?_
  refine .block (key_failed (r := r2) (env.seat paused2.frame frame) failed) fun t eq => ?_
  subst eq
  exact paused2.hand env frame hands_key failed sp2 g2 rfl rfl

/-- PopInt fails for the number of signatures, or the number is out of range. -/
theorem Taking.refuses
    (at_ : Taking p H J sp depth c start table room cost rest.length c.keys.length s)
    (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start (front ++ rest))
    (code : PopCode (c.ground p H I start) lib) (boxes : Boxes p lib H)
    (bad : Bad (fun n => 0 ≤ n ∧ n ≤ c.keys.length) rest)
    (enough : cost + H.charge 24 + H.charge 24 ≤ H.room start) :
    Served p lib (Failed p H J sp depth c start (cost + H.charge 24 + H.charge 24)) s := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, r12⟩, paused, -⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 r12 paused
  subst pc
  have limit := frame.counts
  have large : (word c.keys.length).toNat = c.keys.length := word_nat (by omega)
  refine .block (askNeed (r := r) (env.seat paused.frame frame) stack r8 r6 le_rfl)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  rw [r9, r10] at mem1
  obtain ⟨paused1, -⟩ := paused.puts (n := 520)
    (q := (184, word c.keys.length) :: (328, table) :: fixedWords c) frame mem1 rfl (by decide) rfl
  refine .block (popNeed (r := r1) (env.seat paused1.frame frame) sp1 (paused1.words.get rfl))
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, a2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 a2 mem2
  subst mem2
  refine paused1.asks env frame stock code rfl (by omega) pc2 link2 (by decide) sp2
    (g2.trans (g1.trans thread)) a2 fun r3 m3 d sp3 g3 paused3 popped => ?_
  have seat := env.seat paused3.frame frame
  rcases bad.popped popped with failed | ⟨fine, n, value, small, no⟩
  · refine .block (need_failed (r := r3) seat failed) fun t eq => ?_
    subst eq
    exact (paused3.hand env frame hands_need failed sp3 g3 rfl rfl).mono fun t done =>
      done.raise (Nat.le_add_right _ _)
  refine .block (need_refused (r := r3) seat sp3 fine value small (by omega)
    (paused3.words.get rfl) (by omega))
    fun ⟨_, r4, m4⟩ ⟨⟨at_, link, site, pc4⟩, sp4, g4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 mem4
  subst pc4 mem4
  exact paused3.blame env frame boxes site sp4 (g4.trans g3) rfl rfl enough

/-- The stack has fewer items than signatures. -/
theorem Filing.lacks (at_ : Filing p H J sp depth c flags start keys sigs cost 0 recs s)
    (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start items)
    (code : PopCode (c.ground p H I start) lib) (lt : recs.length < c.sigs.length)
    (enough : cost + recs.length * H.charge 32 + H.charge 24 ≤ H.room start) :
    Served p lib (Failed p H J sp depth c start (cost + recs.length * H.charge 32 + H.charge 24))
      s := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, r12⟩, paused, -⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 r12 paused
  subst pc
  have limit := frame.counts
  refine .block (askSig (r := r) (env.seat paused.frame frame) stack r8 r6
    (by rw [word_int (by omega), word_int (by omega)]; omega) (paused.words.get rfl))
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, t10, t11, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 t10 t11 mem1
  rw [r9, r10, r12] at mem1
  obtain ⟨paused1, -⟩ := paused.puts (n := 520)
    (q := (288, sigs) :: (128, word recs.length) :: (136, word c.sigs.length) ::
      (240, word recs.length) :: filingWords c keys) frame mem1 rfl (by decide) rfl
  refine paused1.lacks frame stock code rfl enough pc1 link1 (by decide) sp1
    (g1.trans thread) t10 t11 fun r2 m2 sp2 g2 failed paused2 => ?_
  refine .block (sig_failed (r := r2) (env.seat paused2.frame frame) failed) fun t eq => ?_
  subst eq
  exact paused2.hand env frame hands_sig failed sp2 g2 rfl rfl

/-- The stack has no extra item. -/
theorem Filing.bare (at_ : Filing p H J sp depth c flags start keys sigs cost 0 recs s)
    (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start items)
    (code : PopCode (c.ground p H I start) lib) (all : recs.length = c.sigs.length)
    (enough : cost + recs.length * H.charge 32 + H.charge 24 ≤ H.room start) :
    Served p lib (Failed p H J sp depth c start (cost + recs.length * H.charge 32 + H.charge 24))
      s := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, r12⟩, paused, -⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 r12 paused
  subst pc
  rw [all] at r8
  refine .block (askDummy (r := r) (env.seat paused.frame frame) stack r8 r6 le_rfl)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  rw [r9, r10] at mem1
  obtain ⟨paused1, -⟩ := paused.puts (n := 520)
    (q := (288, sigs) :: (128, word recs.length) :: filingWords c keys) frame mem1 rfl
    (by decide) rfl
  refine .block (nipDummy (r := r1) (env.seat paused1.frame frame) sp1 (paused1.words.get rfl))
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, a2, b2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 a2 b2 mem2
  subst mem2
  refine paused1.lacks frame stock code rfl enough pc2 link2 (by decide) sp2
    (g2.trans (g1.trans thread)) a2 b2 fun r3 m3 sp3 g3 failed paused3 => ?_
  refine .block (dummy_failed (r := r3) (env.seat paused3.frame frame) failed) fun t eq => ?_
  subst eq
  exact paused3.hand env frame hands_dummy failed sp3 g3 rfl rfl

end BtcLean.Impl.ISA.RV64.Multisig
