import BtcLean.Impl.ISA.RV64.SegwitEnv
import BtcLean.Impl.ISA.RV64.SegwitRoutes
import BtcLean.Impl.ISA.RV64.SegwitSends
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The first two hashes of the btcd BIP143 serializer on RV64

  The serializer writes the cached hash of the outpoints and the cached hash
  of the sequences. For some hash types it writes the zero hash instead.

  Checked claims:
  * For every hash type the appended bytes are `hashPrevouts` and
    `hashSequence` of the signed transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (TxRead.body)
open BtcLean.Script BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a link : Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The three cached hashes belong to this transaction. -/
def Hashed (start : Memory) (v : Args) : Prop :=
  let body := TxRead.body start v.tx
  ShaReply.argument start v.hashes 32 =
      Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) ∧
    ShaReply.argument start (v.hashes + 32) 32 =
      Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) ∧
    ShaReply.argument start (v.hashes + 64) 32 = Sha256.sha256d (encodeElems body.outputs.val)

/-- The zero object holds the zero hash. -/
theorem Stage.zeros (h : Stage' a l cost size msg s) : ShaReply.argument s.mem z 32 = zeroHash := by
  have all : ShaReply.argument s.mem z 32 = List.ofFn fun _ : Fin 32 => (0 : UInt8) :=
    congrArg List.ofFn (funext fun j => congrArg UInt8.ofBitVec (h.clean j.val j.isLt))
  exact all.trans (by decide)

/-- The serializer appends one of the cached hashes. -/
theorem Stage.cached (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    {b src : Word} (off : Nat) (at' : src = v.hashes + word off) (fits : off + 32 ≤ 96)
    (sends : CheckedArrives p s fun u => Enters btcdRV64ShaWriteBase b sp g s.mem u ∧
      Sends d src 32 32 u)
    (even : b &&& ~~~1 = b) (small : size + 32 < 2 ^ 61) (avoid : Avoid l [(8, 32)])
    (next : ∀ t, Stage' b l cost (size + 32)
      (msg ++ ShaReply.argument start (v.hashes + word off) 32) t → Served p lib post t) :
    Served p lib post s := by
  subst at'
  refine .block sends fun u ⟨at_, args⟩ => ?_
  have len : (ShaReply.argument start (v.hashes + word off) 32).length = 32 := by
    simp [ShaReply.argument]
  have span := env.hashes.2.field off 32 fits
  obtain ⟨source, apart⟩ := h.input (env.hashes.1.field off 32 fits) span
  refine h.write env.sha env.deep env.append rfl at_ (by rw [len]; exact args) even (by rw [len])
    (by rw [len]; exact source) (by rw [len]; exact apart) ?_ (by rw [len]; exact small) avoid
    (by rw [len]; exact next)
  rw [len]
  exact h.seat.frame.argument span

/-- The serializer appends the zero hash. -/
theorem Stage.zeroed (h : Stage' a l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i)
    {b : Word} (sends : CheckedArrives p s fun u => Enters btcdRV64ShaWriteBase b sp g s.mem u ∧
      Sends d z 32 32 u) (even : b &&& ~~~1 = b) (small : size + 32 < 2 ^ 61)
    (avoid : Avoid l [(8, 32)])
    (next : ∀ t, Stage' b l cost (size + 32) (msg ++ zeroHash) t → Served p lib post t) :
    Served p lib post s := by
  refine .block sends fun u ⟨at_, args⟩ => ?_
  exact h.write (input := zeroHash) env.sha env.deep env.append rfl at_ args even le_rfl
    (.owned h.zero.1)
    h.zero.2.1.flip h.zeros small avoid next

private theorem anyone (v : Args) : typeWord v &&& 128 = 0 ↔ ¬anyoneCanPay v.hashType := by
  simp only [typeWord, anyoneCanPay, bne_iff_ne, ne_eq, not_not, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x80 : UInt32).toBitVec = 0x80#32 from rfl,
    show (0 : UInt32).toBitVec = 0#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor <;> intro h <;> bv_decide

private theorem plainType (v : Args) : typeWord v &&& 31 ||| 1 ≠ 3 ↔
    ¬isSingle v.hashType ∧ ¬isNone v.hashType := by
  simp only [typeWord, isSingle, isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj]
  rw [UInt32.toBitVec_and, show (0x1f : UInt32).toBitVec = 0x1f#32 from rfl,
    show (3 : UInt32).toBitVec = 3#32 from rfl, show (2 : UInt32).toBitVec = 2#32 from rfl]
  generalize v.hashType.toBitVec = x
  constructor
  · intro h
    constructor <;> intro k <;> apply h <;> bv_decide
  rintro ⟨h, k⟩ all
  bv_decide

/-- The serializer appends `hashPrevouts`. -/
theorem Stage.prevouts (h : Stage' (here + 170) (base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (hashed : Hashed start v) (a0 : s.regs 10 = z)
    (small : size + 32 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 232) ((76, 4, typeWord v &&& 128) :: base link tab d o z v) cost
      (size + 32) (msg ++ hashPrevouts (inputCommitments (TxRead.body start v.tx)) v.hashType) t →
      Served p lib post t) : Served p lib post s := by
  have typeAt : readLE s.mem (sp + 56) 4 = typeWord v :=
    h.seat.holds (56, 4, typeWord v) (by field_mem)
  refine .block (storeFlag (r := s.regs) h.seat env.code h.stack typeAt |> from_pc h.pc)
    fun t ⟨tpc, t2, t27, t10, t6, tm⟩ => ?_
  have ht := h.put (t := t) (b := here + 180) 76 4 _ (typeWord v &&& 128) tm
    (of_decide_eq_true rfl) (by decide) (by
      rw [tm]
      refine (slot_four _ _ _).trans ?_
      bv_decide) ⟨tpc, t2, t27.trans h.thread⟩
  refine .block (routePrevouts (r := t.regs) ht.seat env.code ht.stack ht.thread |> from_pc ht.pc)
    fun u ⟨upc, u2, u27, u10, um⟩ => ?_
  have hu := ht.goto ⟨upc, u2, u27⟩ um
  have tabAt := hu.seat.holds (208, 8, tab) (by field_mem)
  have sinkAt := hu.seat.holds (216, 8, d) (by field_mem)
  rw [t6] at hu
  by_cases all : typeWord v &&& 128 = 0
  · rw [ite_eq_left all] at hu
    refine hu.cached env 0 (BitVec.add_zero _).symm (by decide)
      (sendPrevouts (r := u.regs) hu.seat env.code hu.stack hu.thread tabAt sinkAt
        (hu.seat.holds (144, 8, v.hashes) (by field_mem))
        ⟨Nat.mod_one _, by simpa using env.hashes.1.field 0 1 (by decide)⟩ |> from_pc hu.pc)
      (by decide) small (of_decide_eq_true rfl) fun w hw => ?_
    refine .block (joinPrevouts (r := w.regs) hw.seat env.code hw.stack hw.thread |> from_pc hw.pc)
      fun x ⟨xpc, x2, x27, xm⟩ => next x ?_
    have hx := hw.goto ⟨xpc, x2, x27⟩ xm
    rw [show v.hashes + word 0 = v.hashes from BitVec.add_zero _, hashed.1] at hx
    rw [hashPrevouts, ite_eq_right ((anyone v).mp all)]
    exact hx
  rw [ite_eq_right all] at hu
  have sends := sendNoPrevouts (r := u.regs) hu.seat env.code hu.stack hu.thread tabAt sinkAt
    |> from_pc hu.pc
  rw [u10, t10, a0] at sends
  refine hu.zeroed env sends (by decide) small (of_decide_eq_true rfl) fun w hw => next w ?_
  rw [hashPrevouts, ite_eq_left (not_not.mp fun no => all ((anyone v).mpr no))]
  exact hw

/-- The serializer appends `hashSequence`. -/
theorem Stage.sequences
    (h : Stage' (here + 232) ((76, 4, typeWord v &&& 128) :: base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (hashed : Hashed start v)
    (small : size + 32 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 316) (base link tab d o z v) cost
      (size + 32) (msg ++ hashSequence (inputCommitments (TxRead.body start v.tx)) v.hashType) t →
      Served p lib post t) : Served p lib post s := by
  have flagAt := h.seat.holds (76, 4, typeWord v &&& 128) (.head _)
  have typeAt := h.seat.holds (56, 4, typeWord v) (by field_mem)
  refine .block (routeSequences (r := s.regs) h.seat env.code h.stack h.thread flagAt typeAt
    |> from_pc h.pc) fun u ⟨upc, u2, u27, um⟩ => ?_
  have hu := (h.goto ⟨upc, u2, u27⟩ um).forget (l' := base link tab d o z v) fun q mem =>
    .tail _ mem
  have tabAt := hu.seat.holds (208, 8, tab) (by field_mem)
  have sinkAt := hu.seat.holds (216, 8, d) (by field_mem)
  have both : (typeWord v &&& 128 = 0 ∧ typeWord v &&& 31 ||| 1 ≠ 3) ↔
      ¬(anyoneCanPay v.hashType || isSingle v.hashType || isNone v.hashType) := by
    rw [anyone, plainType]
    simp only [Bool.or_eq_true, not_or, and_assoc]
  by_cases all : typeWord v &&& 128 = 0 ∧ typeWord v &&& 31 ||| 1 ≠ 3
  · rw [ite_eq_left all] at hu
    refine hu.cached env 32 rfl (by decide)
      (sendSequences (r := u.regs) hu.seat env.code hu.stack hu.thread tabAt sinkAt
        (hu.seat.holds (144, 8, v.hashes) (by field_mem))
        ⟨Nat.mod_one _, by simpa using env.hashes.1.field 0 1 (by decide)⟩ |> from_pc hu.pc)
      (by decide) small (of_decide_eq_true rfl) fun w hw => ?_
    refine .block (joinSequences (r := w.regs) hw.seat env.code hw.stack hw.thread |> from_pc hw.pc)
      fun x ⟨xpc, x2, x27, xm⟩ => next x ?_
    have hx := hw.goto ⟨xpc, x2, x27⟩ xm
    rw [show ShaReply.argument start (v.hashes + word 32) 32 = _ from hashed.2.1] at hx
    rw [hashSequence, ite_eq_right (both.mp all)]
    exact hx
  rw [ite_eq_right all] at hu
  refine hu.zeroed env (sendNoSequences (r := u.regs) hu.seat env.code hu.stack hu.thread tabAt
    sinkAt (hu.seat.holds (176, 8, z) (by field_mem)) |> from_pc hu.pc) (by decide) small
    (of_decide_eq_true rfl) fun w hw => next w ?_
  rw [hashSequence, ite_eq_left (not_not.mp fun no => all (both.mpr no))]
  exact hw

end BtcLean.Impl.ISA.RV64.Segwit
