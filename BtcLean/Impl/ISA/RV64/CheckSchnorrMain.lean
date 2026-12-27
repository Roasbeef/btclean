import BtcLean.Impl.ISA.RV64.CheckSchnorrCalls

/-!
  # RV64 CheckSchnorrSignature computes the reference check

  The function reads the hash type from the length and the last byte of
  the signature. It computes the BIP341 hash for the caller's input and
  verifies the first 64 bytes of the signature under the caller's key.

  Checked claims:
  * The function returns true exactly when the reference accepts the
    signature.
  * Otherwise it stores the number of the reference error if the caller
    asks for it.
  * It changes only the error, the cache for the signed output, the marks of
    the signature cache and its stack.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word State readLE put)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (CheckContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core (SchnorrPlaces)
open Core.Bip341 (wide)
open Core.SchnorrVerdict (kind)
open Core.SecpParse (Faithful)
open CoreSha (saved)
open Hasher (Env Point)
open ShaReply (argument)
open StackBlock (Foreign spots)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell : Word} {s : State} {P : SchnorrPlaces}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- After the hash type is known, the result is the one of the reference. -/
private theorem typed (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p lib sp cell s P ctx input out annex ext) (long : Bool) {type : UInt8} {t : State}
    (h : Point routine sp (begun s sp cell) (spots sp work)
      (put (live s.regs cell) 22 (sp + 56#64)) (if long then 160#64 else 276#64) t)
    (type_ : wide type = if long then t.regs 14 else 0) (size : 64 ≤ P.len.toNat)
    (key : argument t.mem (sp + 56#64) 32#64 = argument s.mem P.key 32#64) :
    Served p lib (Reply p sp s P ctx annex ext (ctx.verifySchnorrWith annex ext
      (argument s.mem P.key 32#64) type (argument s.mem P.sig 64#64))) t := by
  have holds : Holds (put (live s.regs cell) 22 (sp + 56#64)) s P cell :=
    ⟨r.errArg, rfl, fun j _ no => by
      simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at no
      simp [put, live, no]⟩
  refine hashed sha r long h type_ r.thisArg r.execArg rfl
    fun u pt res digest same given => ?_
  have holds2 : Holds (put (put (live s.regs cell) 22 (sp + 56#64)) 23 (sp + 88#64)) s P cell :=
    ⟨holds.err, holds.guard, fun j mem no => by
      have : j ≠ 23 := by rintro rfl; exact no (by decide)
      rw [← holds.rest j mem no]
      simp [put, this]⟩
  unfold CheckContext.verifySchnorrWith
  cases eq : Script.Sighash.taproot ctx.spentOutputs ctx.tx ctx.index type annex ext with
  | none =>
    obtain ⟨texts, -⟩ := r.later (before_writes pt.mem)
    have env : Env routine p sp u.mem := by
      simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
    rw [eq] at res
    obtain ⟨v, path, qt, mem⟩ := hashFailed pt env res
    exact .code path (refused r holds2 ⟨qt.pc, qt.top, qt.kept, before_writes qt.mem⟩ (by simp)
      (by simp) (by simp) rfl (mem ▸ given))
  | some hash =>
    rw [eq] at res
    have := judged sha cover rep ⟨r, pt, res, holds2, r.thisArg, r.sigArg, rfl, rfl, size, given⟩
    rwa [same, key, digest hash eq] at this

/-- From its entry to its return, RV64 CheckSchnorrSignature computes the
reference check of the signature. -/
theorem checkSchnorrSignature (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p lib sp cell s P ctx input out annex ext) :
    Served p lib (Reply p sp s P ctx annex ext (ctx.checkSchnorrSignature annex ext
      (argument s.mem P.sig P.len) (argument s.mem P.key 32#64))) s := by
  have start : s = ⟨here, s.regs, s.mem⟩ := by
    obtain ⟨pc, regs, mem⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  have env : Env routine p sp s.mem := by
    simpa using r.stack.env (d := 0) r.texts routine (by simp) (by decide) (by decide)
  have inner {a : Word} {n : Nat} (h : Foreign p.readable block sp a n) :
      Hasher.Foreign routine p sp a n := by
    have := h.nested (y := routine.zone) (d := 0) (by decide)
    simpa using this
  obtain ⟨t, path, pc, mem, top, kept, a3, a7⟩ := enter env r.top ext.isSome r.versionArg
    r.keyLenArg (inner r.globals.got) r.globals.gotEntry (inner r.globals.guard) r.globals.round
  rw [← start] at path
  rw [r.lenArg] at pc
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have given := mem ▸ r.operands.given.after first (by decide)
  have holds : Holds (live s.regs cell) s P cell :=
    ⟨r.errArg, rfl, fun j _ no => by
      simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at no
      simp [live, no]⟩
  have pt {off : Word} (at_ : branch P.len = off) (rs : List (Word × Nat)) :
      Point routine sp (begun s sp cell) rs (live s.regs cell) off t :=
    ⟨pc.trans (by rw [at_]), top, kept, mem ▸ Changes.refl⟩
  refine .code path ?_
  by_cases short : P.len = 64
  · have at_ : branch P.len = 260#64 := by simp [branch, short]
    rw [Core.SchnorrVerdict.body (by simp [argument]) (.inl short)]
    refine keyed sha cover r false (pt at_ _) (a3.trans r.keyArg) fun u h key => ?_
    refine typed sha cover rep r false h ?_ (by rw [short]; decide) key
    simp only [kind, short]
    rfl
  by_cases long : P.len = 65
  · have at_ : branch P.len = 138#64 := by simp [branch, long]
    refine keyed sha cover r true (pt at_ _) (a3.trans r.keyArg) fun u h key => ?_
    have area := r.operands.signature.field 64 1 (by rw [long]; decide)
    have total : Changes (spots sp [block]) s.mem u.mem :=
      (StackBlock.spots_cover first (by decide)).trans (StackBlock.spots_cover h.mem (by decide))
    have byte : readLE u.mem (P.sig + 64#64) 1 = wide (kind s.mem P.sig P.len) := by
      refine (area.keep total (by decide)).trans ?_
      simp only [kind, long]
      simp [readLE, wide]
    obtain ⟨texts, -⟩ := r.later (early (P := P) h.mem)
    have env2 : Env routine p sp u.mem := by
      simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
    obtain ⟨v, path, qt, mem2, at14⟩ := typeSite (kind := kind s.mem P.sig P.len) h env2
      r.sigArg area.1 byte
    refine .code path ?_
    by_cases none : kind s.mem P.sig P.len = 0
    · rw [Core.SchnorrVerdict.zero long none]
      rw [ite_eq_left none] at qt
      have holds2 : Holds (put (live s.regs cell) 22 (sp + 56#64)) s P cell :=
        ⟨r.errArg, rfl, fun j mem no => by
          have : j ≠ 22 := by rintro rfl; exact no (by decide)
          rw [← holds.rest j mem no]
          simp [put, this]⟩
      exact refused r holds2 ⟨qt.pc, qt.top, qt.kept, early qt.mem⟩ (by simp) (by simp) (by simp)
        rfl (mem2 ▸ r.operands.given.after total (by decide))
    · rw [Core.SchnorrVerdict.body (by simp [argument]) (.inr ⟨long, none⟩)]
      rw [ite_eq_right none] at qt
      exact typed sha cover rep r true qt (at14 none).symm (by rw [long]; decide) (mem2 ▸ key)
  · have at_ : branch P.len = 88#64 := by
      unfold branch
      rw [ite_eq_right short, ite_eq_right long]
    rw [Core.SchnorrVerdict.size short long]
    exact refused r holds (pt at_ _) (by simp) (fun _ => a7.trans r.errArg) (by simp) rfl given

end BtcLean.Impl.ISA.RV64.CheckSchnorr
