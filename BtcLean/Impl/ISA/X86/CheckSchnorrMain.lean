import BtcLean.Impl.ISA.X86.CheckSchnorrCalls

/-!
  # x86-64 CheckSchnorrSignature computes the reference check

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

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (CheckContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core (SchnorrPlaces)
open Core.SchnorrVerdict (kind)
open Core.SecpParse (Faithful)
open ShaReply (argument)
open StackBlock (Within spots spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp : Word} {s : State} {P : SchnorrPlaces}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The callee-saved registers after the prologue. -/
abbrev live (s : State) (P : SchnorrPlaces) (ext : Option ScriptPathExtension) : Nat → Word :=
  held s.regs P.this P.sig P.err P.exec (if ext.isSome then 3 else 2)

/-- After the hash type is known, the result is the one of the reference. -/
private theorem typed (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p lib sp s P ctx input out annex ext) {type : UInt8} {t : State}
    (h : Point sp s (before sp P) (keyed (live s P ext) sp) sp 195 t)
    (clean : Changes (spots sp [block]) s.mem t.mem)
    (type_ : (t.regs 8).truncate 8 = type.toBitVec) (size : 64 ≤ P.len.toNat)
    (key : argument t.mem (sp + 16#64) 32#64 = argument s.mem P.key 32#64) :
    Served p lib (Reply p sp s P ctx annex ext (ctx.verifySchnorrWith annex ext
      (argument s.mem P.key 32#64) type (argument s.mem P.sig 64#64))) t := by
  refine hashed sha r h clean type_ rfl rfl (by cases ext <;> rfl)
    fun u pt res digest same spill given => ?_
  unfold CheckContext.verifySchnorrWith
  cases eq : Script.Sighash.taproot ctx.spentOutputs ctx.tx ctx.index type annex ext with
  | none =>
    rw [eq] at res
    obtain ⟨texts, -, -⟩ := r.later (before_writes pt.mem)
    obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
    obtain ⟨⟨pc, top, kept, tls, df⟩, slots, mem⟩ := pt
    dsimp only at *
    subst pc tls
    obtain ⟨-, v, path, vpc, vtls, vmem, vtop, regs⟩ := hashFailed (f := f0) (fs := s.fsBase)
      texts.check r.room top (by rw [res]; decide)
    rw [← vmem] at slots mem given
    exact .code path (refused r ⟨⟨vpc, vtop, fun j at_ => (regs j at_).trans (kept j at_), vtls,
      path.direction.trans df⟩, slots, before_writes mem⟩ rfl (by simp)
        (fun h => absurd h (by decide)) rfl given)
  | some hash =>
    rw [eq] at res
    have := judged sha cover rep ⟨r, pt, res, rfl, rfl, rfl, rfl, spill, size, given⟩
    rwa [same, key, digest hash eq] at this

/-- From its entry to its return, x86-64 CheckSchnorrSignature computes
the reference check of the signature. -/
theorem checkSchnorrSignature (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p lib sp s P ctx input out annex ext) :
    Served p lib (Reply p sp s P ctx annex ext (ctx.checkSchnorrSignature annex ext
      (argument s.mem P.sig P.len) (argument s.mem P.key 32#64))) s := by
  have start : s = ⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  have away : DisjointRead (sp - BitVec.ofNat 64 49384) 49560 (s.fsBase + 40#64) 8 := by
    rw [show sp - BitVec.ofNat 64 49384 = sp + block.1 by
      rw [BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide)]
    exact r.globals.guard.2
  obtain ⟨-, t, path, pc, tls, top, r1, kept, first, slots⟩ := enter (f := s.flags) r.texts.check
    r.room r.top ext.isSome r.versionArg r.keyLenArg r.globals.guard.1 away rfl rfl r.execArg
    r.errArg
  rw [← start] at path
  rw [r.lenArg] at pc
  rw [r.thisArg, r.sigArg] at kept
  have keyAt : t.regs 1 = P.key := r1.trans r.keyArg
  have clean : Changes (spots sp [block]) s.mem t.mem := spots_cover first (by decide)
  have pt {off : Word} (at_ : branch P.len = off) : Point sp s (before sp P) (live s P ext) sp
    off t := by
    refine ⟨⟨pc.trans (by rw [at_]), top, kept, tls, path.direction.trans r.direction⟩, slots, ?_⟩
    have : Changes (spots sp [owned]) s.mem t.mem := spots_cover first (by decide)
    exact this.mono fun _ mem => List.mem_append_right _ mem
  have whole : Within block [block] := by decide
  refine .code path ?_
  by_cases short : P.len = 64
  · have at_ : branch P.len = 368#64 := by simp [branch, short]
    rw [Core.SchnorrVerdict.body (by simp [argument]) (.inl short)]
    refine keyedCall cover r false (pt at_) keyAt clean fun u h clean key => ?_
    obtain ⟨texts, -, -⟩ := r.later (before_writes h.mem)
    obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
    obtain ⟨⟨pc, top, kept, tls, df⟩, slots, mem⟩ := h
    dsimp only at *
    subst pc tls
    obtain ⟨-, v, path, vpc, vtls, vmem, vtop, regs, val⟩ := defaultSite (f := f0)
      (fs := s.fsBase) texts.check
    rw [← vmem] at slots mem key clean
    refine .code path (typed sha cover rep r ⟨⟨vpc, vtop.trans top,
      fun j at_ => (regs j at_).trans (kept j at_), vtls, path.direction.trans df⟩, slots, mem⟩
      clean ?_ (by rw [short]; decide) key)
    simp only [kind, short]
    exact val
  by_cases long : P.len = 65
  · have at_ : branch P.len = 160#64 := by simp [branch, long]
    refine keyedCall cover r true (pt at_) keyAt clean fun u h clean key => ?_
    have area := r.operands.signature.field 64 1 (by rw [long]; decide)
    have byte : readLE u.mem (P.sig + 64#64) 1 =
        (kind s.mem P.sig P.len).toBitVec.zeroExtend 64 := by
      refine (area.keep clean whole).trans ?_
      simp only [kind, long]
      simp [readLE]
    obtain ⟨texts, -, -⟩ := r.later (before_writes h.mem)
    obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
    obtain ⟨⟨pc, top, kept, tls, df⟩, slots, mem⟩ := h
    dsimp only at *
    subst pc tls
    obtain ⟨-, v, path, vpc, vtls, vmem, vtop, regs, val⟩ := typeSite (f := f0) (fs := s.fsBase)
      texts.check (sig := P.sig) (kept 5 (by decide)) _ area.1 byte
    rw [← vmem] at slots mem key clean
    have qt {off : Word} (at_ : (if (kind s.mem P.sig P.len).toBitVec = 0 then (344 : Word)
        else 195) = off) : Point sp s (before sp P) (keyed (live s P ext) sp) sp off v :=
      ⟨⟨vpc.trans (by rw [at_]), vtop.trans top, fun j at_ => (regs j at_).trans (kept j at_),
        vtls, path.direction.trans df⟩, slots, mem⟩
    refine .code path ?_
    by_cases none : kind s.mem P.sig P.len = 0
    · rw [Core.SchnorrVerdict.zero long none]
      exact refused r (qt (off := 344) (by rw [none]; rfl)).early rfl (by simp)
        (fun h => absurd h (by decide)) rfl (r.operands.given.after clean whole)
    · rw [Core.SchnorrVerdict.body (by simp [argument]) (.inr ⟨long, none⟩)]
      have some : ¬(kind s.mem P.sig P.len).toBitVec = 0 := fun h =>
        none (UInt8.toBitVec_inj.mp h)
      exact typed sha cover rep r (qt (off := 195) (ite_eq_right some)) clean val
        (by rw [long]; decide) key
  · have at_ : branch P.len = 101#64 := by
      unfold branch
      rw [ite_eq_right short, ite_eq_right long]
      rfl
    rw [Core.SchnorrVerdict.size short long]
    exact refused r (pt at_).early rfl (by simp) (fun h => absurd h (by decide)) rfl
      (r.operands.given.after clean whole)

end BtcLean.Impl.ISA.X86.CheckSchnorr
