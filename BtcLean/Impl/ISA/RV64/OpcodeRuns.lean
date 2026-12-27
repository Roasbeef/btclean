import BtcLean.Impl.ISA.RV64.AltLoop
import BtcLean.Impl.ISA.RV64.Arithmetic
import BtcLean.Impl.ISA.RV64.EqualLoop
import BtcLean.Impl.ISA.RV64.HashOpcodes
import BtcLean.Impl.ISA.RV64.IfDupRun
import BtcLean.Impl.ISA.RV64.LoopObligations
import BtcLean.Impl.ISA.RV64.MethodLoop
import BtcLean.Impl.ISA.RV64.NumEqualVerify
import BtcLean.Impl.ISA.RV64.OpIf
import BtcLean.Impl.ISA.RV64.OpcodeNeeds
import BtcLean.Impl.ISA.RV64.PickRun
import BtcLean.Impl.ISA.RV64.RollIndexRun
import BtcLean.Impl.ISA.RV64.SigAddLegacy
import BtcLean.Impl.ISA.RV64.SizeRun
import BtcLean.Impl.ISA.RV64.TimelockRun
import BtcLean.Impl.ISA.RV64.VerifyLoop

/-!
  # Every opcode of btcd meets the contract of the loop on RV64

  The dispatcher of btcd calls a function for 56 opcodes. This module puts the
  proofs of these functions together. The four signature opcodes stay premises,
  because they have contracts of their own for the signature hash and for
  secp256k1.

  Checked claims:
  * If the linked image is loaded and the library meets its contracts, then the
    functions of all opcodes outside tapscript do what the Script rule says.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (SpendContext)

variable {j : Job} {lib : Library} {spend : SpendContext} {depth cost inner : Nat}

/-- Find all functions of a list in the list of the image. -/
local macro "all_in_image" : tactic => `(tactic|
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    | in_image)

namespace OpcodeNeeds

/-- The image and the library for a state of the loop. -/
theorem at_ (N : OpcodeNeeds j lib spend depth cost inner) {v : Visit} {m : Memory}
    (extra : j.extra v.I m) : LoopImage (ground j v m).p (ground j v m).I (ground j v m).start :=
  N.image _ _ extra

/-- The budget for the plain form is smaller. -/
theorem le (N : OpcodeNeeds j lib spend depth cost inner) : inner ≤ j.fee := by
  have := N.fees.verify 0 (by decide)
  omega

/-- The routines of a numeric opcode. -/
theorem number (N : OpcodeNeeds j lib spend depth cost inner) {base : Word}
    {code : Array (BitVec 8)}
    (mem : (base, code) ∈ loopTexts ++ runtimeTexts ++ stackTexts ++ opcodeTexts ++ hashTexts) :
    Arithmetic.Known j lib base code := fun _ _ given =>
  ⟨(N.image _ _ given.extra).texts _ mem, (N.at_ given.extra).numbers N.calls⟩

/-- The heap and the stack for a numeric opcode. -/
theorem pays (N : OpcodeNeeds j lib spend depth cost inner) {n : Nat} (few : n ≤ 3) :
    Arithmetic.Pays j n := by
  have := N.fees.number
  have := N.le
  have := N.deep.1
  have := Nat.mul_le_mul_right (j.H.charge 24) few
  exact ⟨by omega, by omega⟩

/-- The routines of a hash opcode. -/
theorem hash (N : OpcodeNeeds j lib spend depth cost inner)
    {type : Word × Array (BitVec 8)} {codes : List (Word × Array (BitVec 8))}
    (one : type ∈ loopTypes) (all : ∀ t ∈ codes,
      t ∈ loopTexts ++ runtimeTexts ++ stackTexts ++ opcodeTexts ++ hashTexts) :
    Digest.Known j lib type codes := fun v m given => by
  have E := N.at_ given.extra
  exact ⟨⟨E.texts _ (by in_image), E.box N.calls, E.texts _ (by in_image),
    E.texts _ (by in_image), E.barrier⟩, E.types _ one, fun t mem => E.texts _ (all t mem)⟩

/-- The routines of OP_IF and OP_NOTIF. -/
theorem opens (N : OpcodeNeeds j lib spend depth cost inner) {v : Visit} {m : Memory}
    {base : Word} {code : Array (BitVec 8)} (extra : j.extra v.I m)
    (mem : (base, code) ∈ loopTexts ++ runtimeTexts ++ stackTexts ++ opcodeTexts ++ hashTexts) :
    OpIf.Known (ground j v m) lib base code := by
  have E := N.at_ extra
  exact {
    self := E.texts _ mem
    pop := E.popIf N.calls N.write
    jump := E.texts _ (by in_image)
    body := E.texts _ (by in_image)
    type := E.types _ (by in_image)
    barrier := E.barrier
    grow := N.calls.words }

/-- The routines and the transaction for a timelock opcode. -/
theorem time (N : OpcodeNeeds j lib spend depth cost inner) {base : Word}
    {code : Array (BitVec 8)}
    (mem : (base, code) ∈ loopTexts ++ runtimeTexts ++ stackTexts ++ opcodeTexts ++ hashTexts) :
    Timelock.Known j lib spend base code := fun v m given => by
  have E := N.at_ given.extra
  exact ⟨E.texts _ mem, ⟨E.texts _ (by in_image), E.box N.calls⟩, N.times _ _ given.extra⟩

/-- OP_EQUALVERIFY from entry to return. -/
theorem equalVerify (N : OpcodeNeeds j lib spend depth cost inner) :
    Runs j lib btcdRV64OpcodeEqualVerifyBase opcodeArgs 136 := by
  have deep := N.deep
  have number := N.fees.number
  have byte := N.fees.message 1 (by decide)
  have h := equal_verify_runs (j := j.plain inner) (lib := lib) (d := depth) (fee := j.fee)
    ⟨by change 312 ≤ j.need - 48; omega, by change 120 + depth ≤ j.need - 48; omega⟩
    ⟨by change j.H.charge 24 ≤ inner; omega, by change j.H.charge 1 ≤ inner; omega⟩
    (fun v m extra => (N.at_ extra).equal N.calls)
    (fun I m extra => (N.image I m extra).texts _ (by in_image))
    (fun v m extra => (N.at_ extra).verify N.calls N.write N.data) N.fees.verify
  rwa [Job.plain_under (by omega)] at h

/-- OP_NUMEQUALVERIFY from entry to return. -/
theorem numEqualVerify (N : OpcodeNeeds j lib spend depth cost inner) :
    Runs j lib btcdRV64OpNumEqualVerifyBase opcodeArgs 157 := by
  have deep := N.deep
  have number := N.fees.number
  have le := N.le
  have h := Arithmetic.numEqualVerify_runs (j := (j.plain inner).pay j.fee) (lib := lib)
    (one := inner) (two := j.fee - inner) (by change inner + (j.fee - inner) ≤ j.fee; omega)
    (fun I m extra => (N.image I m extra).texts _ (by in_image))
    (fun v m given => ⟨(N.image _ _ given.extra).texts _ (by in_image),
      (N.at_ given.extra).numbers N.calls⟩)
    ⟨by change 2 * j.H.charge 24 + j.H.charge 9 ≤ inner; omega,
      by change 232 ≤ j.need - 48; omega⟩
    (fun v m extra => (N.at_ extra).verify N.calls N.write N.data)
    (by change 232 ≤ j.need - 48; omega) (fun n le29 => by
      have := N.fees.verify n le29
      change j.H.charge 24 + j.H.charge n + j.H.charge 24 ≤ j.fee - inner
      omega)
  rwa [Job.plain_under (by omega)] at h

end OpcodeNeeds

/-- Every opcode function does what the Script rule says, if the signature
opcodes do. -/
theorem OpcodeNeeds.obligations_with (N : OpcodeNeeds j lib spend depth cost inner)
    (sig : Runs j lib btcdRV64OpcodeCheckSigBase opcodeArgs 172)
    (sigVerify : Runs j lib btcdRV64OpCheckSigVerifyBase opcodeArgs 173)
    (multi : Runs j lib btcdRV64OpCheckMultiSigBase opcodeArgs 174)
    (multiVerify : Runs j lib btcdRV64OpCheckMultiSigVerifyBase opcodeArgs 175)
    (sigAdd : Runs j lib btcdRV64OpcodeCheckSigAddBase opcodeArgs 186) :
    Obligations j lib := by
  have deep := N.deep
  have le := N.le
  have number := N.fees.number
  have one : j.H.charge 24 ≤ j.fee := by omega
  have two : 2 * j.H.charge 24 ≤ j.fee := by omega
  have nine : j.H.charge 9 ≤ j.fee := by omega
  have byte : j.H.charge 1 ≤ j.fee := by have := N.fees.message 1 (by decide); omega
  have wide : j.H.charge 32 ≤ j.fee := by have := N.fees.message 32 (by decide); omega
  have hash : j.H.charge 20 + cost ≤ j.fee := N.fees.hash.trans le
  have message : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee := fun n small =>
    (N.fees.message n small).trans le
  have conditions : PaysGrowth j.H j.ctx.script.length j.growth j.fee :=
    fun n k few more wide small =>
      (N.fees.conditions n k few more wide small).trans (Nat.add_le_add_right le _)
  have verify : ∀ n ≤ 29, j.H.charge 24 + j.H.charge n + j.H.charge 24 ≤ j.fee := fun n small =>
    (Nat.le_add_left _ _).trans (N.fees.verify n small)
  have stack : ∀ (v : Visit) m, j.extra v.I m → Method.StackNeeds j.p lib j.H v.I m :=
    fun v m extra => (N.at_ extra).stack N.calls
  have error : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib := fun v m extra =>
    (N.at_ extra).error N.calls N.data
  have methods : ∀ (v : Visit) m, j.extra v.I m → Method.MethodCode j.p lib j.H v.I m :=
    fun v m extra => (N.at_ extra).methods N.calls
  refine {
    known := fun I m extra => ⟨(N.image I m extra).texts _ (by in_image), (N.image I m extra).table⟩
    barrier := fun I m extra => (N.image I m extra).barrier
    push := fun v m extra => (N.at_ extra).push N.calls
    error := error
    deep := by omega
    number := nine
    message := message
    calls := fun op off fn mem => ?_
    methods := fun op n off fn mem => methods_run methods (by omega) one op n off fn mem
    verify := verify_runs (fun v m extra => (N.at_ extra).verify N.calls N.write N.data) (by omega)
      verify
    nip := nip_runs methods (by omega) one
    tuck := tuck_runs methods (by omega) one }
  simp only [opcodeSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  have name {n : Nat} (eq : op.toNat = n) : op = UInt8.ofNat n := by rw [← eq, UInt8.ofNat_toNat]
  rcases mem with ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ |
    ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ |
    ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ |
    ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ |
    ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ |
    ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ |
    ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ | ⟨eq, -, rfl⟩ |
    ⟨eq, -, rfl⟩ <;>
    obtain rfl := name eq
  · exact OpIf.opcodeIf_runs (fun v m extra => N.opens extra (by in_image)) (by omega) one
      conditions
  · exact OpIf.opcodeNotIf_runs (fun v m extra => N.opens extra (by in_image)) (by omega) one
      conditions
  · exact toAlt_runs (by omega) one (fun v m extra => (N.at_ extra).texts _ (by in_image)) stack
  · exact fromAlt_runs (by omega) one (fun v m extra => (N.at_ extra).texts _ (by in_image)) stack
  · exact if_dup_runs (by omega) one (fun v m extra => (N.at_ extra).texts _ (by in_image)) stack
  · exact pick_runs (by omega) two (fun v m extra => (N.at_ extra).texts _ (by in_image))
      fun v m extra => ⟨stack v m extra, (N.at_ extra).popNumber N.calls N.write⟩
  · exact roll_runs (by omega) two (fun v m extra => ⟨(N.at_ extra).texts _ (by in_image),
      (N.at_ extra).texts _ (by in_image)⟩)
      fun v m extra => ⟨stack v m extra, (N.at_ extra).popNumber N.calls N.write⟩
  · exact size_runs (by omega) ⟨one, nine⟩ (fun v m extra => (N.at_ extra).texts _ (by in_image))
      fun v m extra => ⟨stack v m extra, (N.at_ extra).push N.calls⟩
  · exact equal_runs (by omega) ⟨one, byte⟩ fun v m extra => (N.at_ extra).equal N.calls
  · exact N.equalVerify
  · exact Arithmetic.oneAdd_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.oneSub_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.negate_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.abs_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.not_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.notEqual_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.add_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.sub_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.boolAnd_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.boolOr_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.numEqual_runs (N.number (by in_image)) (N.pays (by decide))
  · exact N.numEqualVerify
  · exact Arithmetic.numNotEqual_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.lessThan_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.greaterThan_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.lessThanOrEqual_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.greaterThanOrEqual_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.min_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.max_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Arithmetic.within_runs (N.number (by in_image)) (N.pays (by decide))
  · exact Digest.ripemd160_runs N.calls.hashes N.calls.digest (N.hash (by in_image)
      (by all_in_image)) hash one (by omega)
  · exact Digest.sha1_runs N.calls.hashes N.calls.digest (N.hash (by in_image)
      (by all_in_image)) hash one (by omega)
  · exact Digest.sha256_runs N.calls.hashes N.calls.sha (N.hash (by in_image)
      (by all_in_image)) wide one (by omega)
  · exact Digest.hash160_runs N.calls.hash160 N.calls.digest (N.hash (by in_image)
      (by all_in_image)) hash one (by omega)
  · exact Digest.hash256_runs N.calls.hashes N.calls.sha (N.hash (by in_image)
      (by all_in_image)) wide one (by omega)
  · exact sig
  · exact sigVerify
  · exact multi
  · exact multiVerify
  · exact Timelock.checkLockTimeVerify_runs (N.time (by in_image)) two (by omega)
  · exact Timelock.checkSequenceVerify_runs (N.time (by in_image)) two (by omega)
  · exact sigAdd

/-- Every opcode function outside tapscript does what the Script rule says, if
OP_CHECKSIG, OP_CHECKMULTISIG and their VERIFY forms do. -/
theorem OpcodeNeeds.obligations (N : OpcodeNeeds j lib spend depth cost inner)
    (plain : j.ctx.sigVersion ≠ .tapscript)
    (sig : Runs j lib btcdRV64OpcodeCheckSigBase opcodeArgs 172)
    (sigVerify : Runs j lib btcdRV64OpCheckSigVerifyBase opcodeArgs 173)
    (multi : Runs j lib btcdRV64OpCheckMultiSigBase opcodeArgs 174)
    (multiVerify : Runs j lib btcdRV64OpCheckMultiSigVerifyBase opcodeArgs 175) :
    Obligations j lib := by
  have deep := N.deep
  exact N.obligations_with sig sigVerify multi multiVerify
    (checkSigAdd_runs (fun I m extra => (N.image I m extra).texts _ (by in_image))
      (fun I m extra => (N.image I m extra).table)
      (fun _ _ extra => (N.at_ extra).error N.calls N.data) plain (by omega)
      fun n small => (N.fees.message n small).trans N.le)

end BtcLean.Impl.ISA.RV64.Loop
