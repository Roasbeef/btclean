import BtcLean.Impl.ISA.LoopScriptCode
import BtcLean.Impl.ISA.X86.CheckSigFollows
import BtcLean.Impl.ISA.X86.LoopObligations
import BtcLean.Impl.ISA.X86.LoopPrices
import BtcLean.Impl.ISA.X86.LoopWitnessNeeds
import BtcLean.Impl.ISA.X86.MultisigFollows
import BtcLean.Impl.ISA.X86.SigAddLegacy
import BtcLean.Impl.ISA.X86.TimelockRun

/-!
  # The signature opcodes and the timelock opcodes in the x86-64 script loop

  Checked claims:
  * With the image, the library, the transaction and enough stack and heap,
    OP_CHECKSIG, OP_CHECKMULTISIG, OP_CHECKLOCKTIMEVERIFY and
    OP_CHECKSEQUENCEVERIFY do what the Script rule says. OP_CHECKSIGADD fails.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (checkMultiSig checkSig)

variable {j : Job} {lib : Library} {f : Fees} {ctx : SpendContext} {mark sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- The premises of the signature opcodes, with the signature cache `sc`. For the
inputs `I` and the memory `m` of each opcode, `C I m` allows the cache, and
CheckSignature meets its contract for the caches that `C I m` allows. -/
theorem checks_needBy (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark sc)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p)
    (P : Prices j f) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (witness : j.ctx.sigVersion = .witnessV0 → WitnessNeeds j lib f ctx)
    (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (allowed : ∀ I m, j.extra I m → C I m sc)
    (checks : ∀ I m, j.extra I m → Ecdsa.Needs j.p lib j.H f.stack f.check I m →
      SigCache.Checks j.p lib j.H (120 + f.stack) f.check I m (C I m)) :
    CheckNeeds j lib f.stack f.parse f.sha f.check f.ask f.wire ctx ctx.index C where
  ecdsa := ecdsa
  checker := checker
  known I m h := (spend I m h).checksBy (image I m h) r ((r.signing I m).cached (checks I m h))
    (allowed I m h)
  segwit kind I m h := (witness kind).segwit (spend I m h) r user h
  list := list
  deep := P.deep
  cached := P.cached

/-- The premises of the signature opcodes, with no signature cache. -/
theorem checks_need (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p)
    (P : Prices j f) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (witness : j.ctx.sigVersion = .witnessV0 → WitnessNeeds j lib f ctx)
    (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0) :
    CheckNeeds j lib f.stack f.parse f.sha f.check f.ask f.wire ctx ctx.index :=
  checks_needBy image spend r user P ecdsa witness checker list (fun _ _ _ => rfl)
    fun I m _ => (r.signing I m).checks

/-- opcodeCheckSig follows its rule for OP_CHECKSIG and OP_CHECKSIGVERIFY. -/
theorem checkSig_plug {op : UInt8} (needs : CheckNeeds j lib f.stack f.parse f.sha f.check f.ask
    f.wire ctx ctx.index C) (P : Prices j f) (bare : ¬Bare op) :
    Follows j lib btcdAMD64OpcodeCheckSigBase op (checkSig j.ctx false) :=
  CheckSigLoop.checkSig_follows needs bare
    (fun _ _ _ given name => not_keyHash (name ▸ given.running) bare)
    (by have := P.small 0 (by decide); omega) P.checkSig P.witness

/-- opcodeCheckMultiSig follows its rule for OP_CHECKMULTISIG and
OP_CHECKMULTISIGVERIFY. -/
theorem checkMultiSig_plug {op : UInt8} (needs : CheckNeeds j lib f.stack f.parse f.sha f.check
    f.ask f.wire ctx ctx.index C) (P : Prices j f) (bare : ¬Bare op) :
    Follows j lib btcdAMD64OpCheckMultiSigBase op (checkMultiSig j.ctx false) :=
  Multisig.checkMultiSig_follows needs bare
    (fun _ _ _ given name => not_keyHash (name ▸ given.running) bare) (P.operands needs.ecdsa)
    (P.checkMultiSig needs.ecdsa)

/-- The other opcodes that read the transaction, and OP_CHECKSIGADD. -/
def checkSites : List (Nat × Word) :=
  [(172, 0x792360), (174, 0x793540), (177, 0x78f960), (178, 0x78fc60), (186, 0x793020)]

/-- Every one of these opcodes does what the Script rule says, with the signature
cache `sc` that `C` allows. -/
theorem checks_plugBy (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark sc)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p)
    (P : Prices j f) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (witness : j.ctx.sigVersion = .witnessV0 → WitnessNeeds j lib f ctx)
    (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (allowed : ∀ I m, j.extra I m → C I m sc)
    (checks : ∀ I m, j.extra I m → Ecdsa.Needs j.p lib j.H f.stack f.check I m →
      SigCache.Checks j.p lib j.H (120 + f.stack) f.check I m (C I m))
    (op : UInt8) (fn : Word) (site : (op.toNat, fn) ∈ checkSites) :
    Handles j lib fn opcodeArgs op := by
  have needs := checks_needBy image spend r user P ecdsa witness checker list allowed checks
  have small := P.small 0 (by decide)
  have deep := P.deep
  have times : j.ctx.checker.checkLockTime = ctx.checkLockTime ∧
      j.ctx.checker.checkSequence = ctx.checkSequence := by
    rw [checker]
    exact ⟨rfl, rfl⟩
  have time {base : Word} {code : Array (BitVec 8)} (mem : (base, code) ∈ loopTexts) :
      Timelock.Known j lib f.stack ctx base code := fun _ _ given =>
    have h := image _ _ given.extra
    ⟨h.text mem, h.number r, (spend _ _ given.extra).time times⟩
  simp only [checkSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ <;>
    obtain rfl := byte_name name
  · exact CheckSigLoop.checkSig_runs (checkSig_plug needs P (by unfold Bare; decide))
  · exact Multisig.checkMultiSig_runs (checkMultiSig_plug needs P (by unfold Bare; decide))
  · exact Timelock.checkLockTimeVerify_runs (time (by simp [loopTexts])) (by omega) (by omega)
  · exact Timelock.checkSequenceVerify_runs (time (by simp [loopTexts])) (by omega) (by omega)
  · exact sigAdd_refuses (by simpa using ecdsa)
      (fun I m h => (image I m h).text (by simp [loopTexts, SigAdd.here]))
      (fun I m h => (image I m h).table) (fun I m h => (image I m h).error r) (by omega)
      fun n le => by have := P.small n le; omega

/-- Every one of these opcodes does what the Script rule says, with no signature
cache. -/
theorem checks_plug (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p)
    (P : Prices j f) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (witness : j.ctx.sigVersion = .witnessV0 → WitnessNeeds j lib f ctx)
    (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (op : UInt8) (fn : Word) (site : (op.toNat, fn) ∈ checkSites) :
    Handles j lib fn opcodeArgs op :=
  checks_plugBy (C := fun _ _ sc => sc = 0) image spend r user P ecdsa witness checker list
    (fun _ _ _ => rfl) (fun I m _ => (r.signing I m).checks) op fn site

end BtcLean.Impl.ISA.X86.Loop
