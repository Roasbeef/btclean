import BtcLean.Impl.ISA.X86.LoopPlugChecks
import BtcLean.Impl.ISA.X86.LoopPlugNumbers
import BtcLean.Impl.ISA.X86.LoopPlugStack
import BtcLean.Impl.ISA.X86.NumEqualVerify

/-!
  # All opcodes of btcd's x86-64 script loop

  The loop needs one proof for every opcode. This module puts them together. A
  VERIFY form runs a check and then abstractVerify, so it may take more from the
  heap than the check, and it uses 56 more bytes of the stack.

  Checked claims:
  * With one image, one library, the transaction and enough stack and heap,
    every obligation of the loop holds for a script under the legacy rules and
    for the script of a version-zero witness program.
  * For any other script version it is enough that the opcodes that read the
    transaction follow their rules.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (checkMultiSig checkSig)

variable {j : Job} {lib : Library} {f : Fees} {ctx : SpendContext} {F : Nat}
  {mark : Word}

/-- The addresses in the four lists are the addresses in the table of the
dispatcher. The three opcodes that remain are the VERIFY forms. -/
private theorem sites_split : ∀ e ∈ opcodeSites,
    (e.1, e.2.2.2) ∈ shuffleSites ++ numberSites ++ hashSites ++ checkSites ∨
    (e.1, e.2.2.2) ∈ [(157, btcdAMD64OpNumEqualVerifyBase),
      (173, btcdAMD64OpCheckSigVerifyBase), (175, btcdAMD64OpCheckMultiSigVerifyBase)] := by
  decide

/-- Every obligation of the loop holds if the opcodes that read the transaction follow their
rules. The script version is arbitrary. The two VERIFY forms run the check with the smaller fee
and with less of the stack. -/
theorem obligations_of (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p) (P : Prices j f)
    (more : ∀ n ≤ 29, j.fee + (j.H.charge n + j.H.charge 24) ≤ F)
    (checks : ∀ (op : UInt8) (fn : Word), (op.toNat, fn) ∈ checkSites →
      Handles ((j.pay F).under 56) lib fn opcodeArgs op)
    (one : Follows j lib btcdAMD64OpcodeCheckSigBase 173 (checkSig j.ctx false))
    (many : Follows j lib btcdAMD64OpCheckMultiSigBase 175 (checkMultiSig j.ctx false)) :
    Obligations ((j.pay F).under 56) lib f.stack := by
  have le : j.fee ≤ F := (Nat.le_add_right _ _).trans (more 0 (by decide))
  have Q : Prices ((j.pay F).under 56) f := P.raise le
  have deep := P.deep
  have verify (v : Visit) (m : Memory) (h : j.extra v.I m) := (image _ _ h).verify r
  have named (op : UInt8) (v : Visit) (m : Memory) (h : j.extra v.I m) :=
    (image _ _ h).named op
  have price (op : UInt8) (v : Visit) (m : Memory) (h : j.extra v.I m) :
      j.fee + (j.H.charge ((readLE m (record btcdAMD64OpcodesBase op + 16) 8).toNat + 7) +
        j.H.charge 24) ≤ F := more _ (by have := (image _ _ h).short op; omega)
  have forms : CheckVerifies j lib f.stack F := {
    checkSig := fun I m h => (image I m h).text (by simp [loopTexts])
    checkMultiSig := fun I m h => (image I m h).text (by simp [loopTexts])
    verify := verify
    named := fun op _ => named op
    deep := by omega
    price := fun op _ => price op }
  obtain ⟨methods, nip, tuck⟩ := methods_plug (j := (j.pay F).under 56) image r Q
  refine {
    known := fun I m h => (image I m h).dispatches
    push := fun I m h => (image I m h).push r
    error := fun I m h => (image I m h).error r
    deep := by have := Q.deep; omega
    number := by have := Q.small 9 (by decide); omega
    message := fun n le => by have := Q.small n le; omega
    calls := fun op off n fn site => ?_
    methods := methods
    verify := verify_plug (j := (j.pay F).under 56) image r Q
    nip := nip
    tuck := tuck }
  rcases sites_split _ site with place | place
  · simp only [List.mem_append] at place
    rcases place with ((place | place) | place) | place
    · exact shuffles_plug (j := (j.pay F).under 56) image r Q op fn place
    · exact numbers_plug (j := (j.pay F).under 56) image r Q op fn place
    · exact hashes_plug (j := (j.pay F).under 56) image r Q user op fn place
    · exact checks op fn place
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at place
    rcases place with ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ <;>
      obtain rfl := byte_name name
    · refine Arithmetic.numEqualVerify_runs (j := j.pay F) (one := j.fee) (two := F - j.fee)
        (by change j.fee + (F - j.fee) ≤ F; omega)
        (fun I m h => (image I m h).text (by simp [loopTexts]))
        (fun _ _ given => ?_) ?_ verify (named _) fun v m h => ?_
      · have h := image _ _ given.extra
        exact ⟨h.text (by simp [loopTexts]), h.pop r, h.push r⟩
      · have := P.small 9 (by decide)
        exact ⟨by change 2 * j.H.charge 24 + j.H.charge 9 ≤ j.fee; omega,
          by change 256 + f.stack ≤ j.need; omega, by change 320 ≤ j.need; omega⟩
      · have := price 0x9d v m h
        change j.H.charge _ + j.H.charge 24 ≤ F - j.fee
        omega
    · exact checkSigVerify_runs forms one
    · exact checkMultiSigVerify_runs forms many

/-- Every obligation of the loop holds for a legacy script and for the script of a version-zero
witness program, with the signature cache `sc`. For the inputs `I` and the memory `m` of each
opcode `C I m` allows it, and CheckSignature meets its contract for the caches that `C I m`
allows. -/
theorem obligationsBy {C : (Word → Prop) → Memory → Word → Prop} {sc : Word}
    (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark sc)
    (r : Runtime j.p lib j.H f)
    (user : Canonical j.p) (P : Prices j f) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (witness : j.ctx.sigVersion = .witnessV0 → WitnessNeeds j lib f ctx)
    (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (more : ∀ n ≤ 29, j.fee + (j.H.charge n + j.H.charge 24) ≤ F)
    (allowed : ∀ I m, j.extra I m → C I m sc)
    (checks : ∀ I m, j.extra I m → Ecdsa.Needs j.p lib j.H f.stack f.check I m →
      SigCache.Checks j.p lib j.H (120 + f.stack) f.check I m (C I m)) :
    Obligations ((j.pay F).under 56) lib f.stack :=
  have needs := checks_needBy image spend r user P ecdsa witness checker list allowed checks
  obligations_of image r user P more
    (checks_plugBy (j := (j.pay F).under 56) image spend r user
      (P.raise ((Nat.le_add_right _ _).trans (more 0 (by decide)))) ecdsa
      (fun kind => (witness kind).raise) checker list allowed checks)
    (checkSig_plug needs P (by unfold Bare; decide))
    (checkMultiSig_plug needs P (by unfold Bare; decide))

/-- Every obligation of the loop holds for a legacy script and for the script of a version-zero
witness program, with no signature cache. -/
theorem obligations (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark)
    (r : Runtime j.p lib j.H f)
    (user : Canonical j.p) (P : Prices j f) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (witness : j.ctx.sigVersion = .witnessV0 → WitnessNeeds j lib f ctx)
    (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (more : ∀ n ≤ 29, j.fee + (j.H.charge n + j.H.charge 24) ≤ F) :
    Obligations ((j.pay F).under 56) lib f.stack :=
  obligationsBy (C := fun _ _ sc => sc = 0) image spend r user P ecdsa witness checker list more
    (fun _ _ _ => rfl) fun I m _ => (r.signing I m).checks

end BtcLean.Impl.ISA.X86.Loop
