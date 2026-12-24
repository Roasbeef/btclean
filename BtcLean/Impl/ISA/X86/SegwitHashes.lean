import BtcLean.Impl.ISA.X86.SegwitEnv
import BtcLean.Impl.ISA.X86.SegwitRoutes
import BtcLean.Impl.ISA.X86.SegwitSends
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The first two hashes of the btcd BIP143 serializer on x86-64

  The serializer writes the cached hash of the outpoints and the cached hash
  of the sequences. For some hash types it writes the zero hash instead.

  Checked claims:
  * For every hash type the appended bytes are `hashPrevouts` and
    `hashSequence` of the signed transaction.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (TxRead.body)
open BtcLean.Script BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a : Word}
  {link : Word × Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The zero object holds the zero hash. -/
theorem Stage.zeros (h : Stage' a l cost size msg s) : ShaReply.argument s.mem z 32 = zeroHash := by
  have all : ShaReply.argument s.mem z 32 = List.ofFn fun _ : Fin 32 => (0 : UInt8) :=
    congrArg List.ofFn (funext fun j => congrArg UInt8.ofBitVec (h.clean j.val j.isLt))
  exact all.trans (by decide)

/-- The serializer appends one of the cached hashes. -/
theorem Stage.cached (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    {b src : Word} (off : Nat) (at' : src = v.hashes + word off) (fits : off + 32 ≤ 96)
    (sends : CheckedArrives p s fun u => Enters btcdAMD64ShaWriteBase b sp g s.mem u ∧
      Sends d src 32 32 u)
    (canonical : b.toNat < 2 ^ 47) (small : size + 32 < 2 ^ 61) (avoid : Avoids l [(0, 32)])
    (next : ∀ t, Stage' b l cost (size + 32)
      (msg ++ ShaReply.argument start (v.hashes + word off) 32) t → Served p lib post t) :
    Served p lib post s := by
  subst at'
  refine .block sends fun u ⟨at_, args⟩ => ?_
  have len : (ShaReply.argument start (v.hashes + word off) 32).length = 32 := by
    simp [ShaReply.argument]
  have span := env.hashes.2.field off 32 fits
  obtain ⟨source, apart⟩ := h.input (env.hashes.1.field off 32 fits) span
  refine h.write env.sha env.deep env.append rfl at_ (by rw [len]; exact args) canonical
    (by rw [len])
    (by rw [len]; exact source) (by rw [len]; exact apart) ?_ (by rw [len]; exact small) avoid
    (by rw [len]; exact next)
  rw [len]
  exact h.seat.frame.argument span

/-- The serializer appends the zero hash. -/
theorem Stage.zeroed (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    {b : Word} (sends : CheckedArrives p s fun u => Enters btcdAMD64ShaWriteBase b sp g s.mem u ∧
      Sends d z 32 32 u) (canonical : b.toNat < 2 ^ 47) (small : size + 32 < 2 ^ 61)
    (avoid : Avoids l [(0, 32)])
    (next : ∀ t, Stage' b l cost (size + 32) (msg ++ zeroHash) t → Served p lib post t) :
    Served p lib post s := by
  refine .block sends fun u ⟨at_, args⟩ => ?_
  exact h.write (input := zeroHash) env.sha env.deep env.append rfl at_ args canonical le_rfl
    (.owned h.zero.1)
    h.zero.2.1.flip h.zeros small avoid next

/-- The serializer appends `hashPrevouts`. Each case has its own way to the
test of the next hash. -/
theorem Stage.prevouts (h : Stage' (here + 199) (base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (hashed : Hashed start v) (a0 : s.regs 0 = z)
    (small : size + 32 < 2 ^ 61)
    (next : ∀ t b, b = here + 246 ∨ b = here + 291 → Stage' b (base link tab d o z v) cost
      (size + 32) (msg ++ hashPrevouts (inputCommitments (TxRead.body start v.tx)) v.hashType) t →
      Served p lib post t) : Served p lib post s := by
  have typeAt : readLE s.mem (sp + 52) 4 = typeWord v :=
    h.seat.holds (52, 4, typeWord v) (by field_mem)
  refine .block (routePrevouts h.seat env.code env.user h.run typeAt) fun u ⟨ur, u0, um⟩ => ?_
  have hu := h.goto ur um
  have tabAt := hu.seat.holds (192, 8, tab) (by field_mem)
  have sinkAt := hu.seat.holds (200, 8, d) (by field_mem)
  by_cases all : typeWord v &&& 128 = 0
  · rw [ite_eq_left all] at hu
    refine hu.cached env 0 (BitVec.add_zero _).symm (by decide)
      (sendPrevouts hu.seat env.code env.user env.push hu.run tabAt sinkAt
        (hu.seat.holds (120, 8, v.hashes) (by field_mem))
        (env.user.read (by simpa using env.hashes.1.field 0 1 (by decide))))
      (by decide) small (of_decide_eq_true rfl) fun w hw => next w _ (.inl rfl) ?_
    rw [show v.hashes + word 0 = v.hashes from BitVec.add_zero _, hashed.1] at hw
    rw [hashPrevouts, ite_eq_right ((anyone v).mp all)]
    exact hw
  rw [ite_eq_right all] at hu
  have sends := sendNoPrevouts hu.seat env.code env.user env.push hu.run tabAt sinkAt
  rw [u0, a0] at sends
  refine hu.zeroed env sends (by decide) small (of_decide_eq_true rfl) fun w hw =>
    next w _ (.inr rfl) ?_
  rw [hashPrevouts, ite_eq_left (not_not.mp fun no => all ((anyone v).mpr no))]
  exact hw

/-- The serializer appends `hashSequence`. -/
theorem Stage.sequences
    (h : Stage' a (base link tab d o z v) cost size msg s) (from_ : a = here + 246 ∨ a = here + 291)
    (env : Env p lib H depth I start e fee v raw i) (hashed : Hashed start v)
    (small : size + 32 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 394) (base link tab d o z v) cost
      (size + 32) (msg ++ hashSequence (inputCommitments (TxRead.body start v.tx)) v.hashType) t →
      Served p lib post t) : Served p lib post s := by
  have typeAt := h.seat.holds (52, 4, typeWord v) (by field_mem)
  refine .block (routeSequences h.seat env.code env.user from_ h.run typeAt)
    fun u ⟨ur, um⟩ => ?_
  have hu := h.goto ur um
  have tabAt := hu.seat.holds (192, 8, tab) (by field_mem)
  have sinkAt := hu.seat.holds (200, 8, d) (by field_mem)
  have both : (typeWord v &&& 128 = 0 ∧ typeWord v &&& 31 ||| 1 ≠ 3) ↔
      ¬(anyoneCanPay v.hashType || isSingle v.hashType || isNone v.hashType) := by
    rw [anyone, plainType]
    simp only [Bool.or_eq_true, not_or, and_assoc]
  by_cases all : typeWord v &&& 128 = 0 ∧ typeWord v &&& 31 ||| 1 ≠ 3
  · rw [ite_eq_left all] at hu
    refine hu.cached env 32 rfl (by decide)
      (sendSequences hu.seat env.code env.user env.push hu.run tabAt sinkAt
        (hu.seat.holds (120, 8, v.hashes) (by field_mem))
        (env.user.read (by simpa using env.hashes.1.field 0 1 (by decide))))
      (by decide) small (of_decide_eq_true rfl) fun w hw => ?_
    refine .block (joinSequences hw.seat env.code hw.run)
      fun x ⟨xr, xm⟩ => next x ?_
    have hx := hw.goto xr xm
    rw [show ShaReply.argument start (v.hashes + word 32) 32 = _ from hashed.2.1] at hx
    rw [hashSequence, ite_eq_right (both.mp all)]
    exact hx
  rw [ite_eq_right all] at hu
  refine hu.zeroed env (sendNoSequences hu.seat env.code env.user env.push hu.run tabAt
    sinkAt (hu.seat.holds (152, 8, z) (by field_mem))) (by decide) small
    (of_decide_eq_true rfl) fun w hw => next w ?_
  rw [hashSequence, ite_eq_left (not_not.mp fun no => all (both.mpr no))]
  exact hw

end BtcLean.Impl.ISA.X86.Segwit
