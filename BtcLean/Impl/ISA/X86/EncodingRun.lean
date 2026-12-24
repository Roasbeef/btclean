import BtcLean.Impl.ISA.Spend.DerFields
import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Impl.ISA.X86.EncodingNeeds
import BtcLean.Impl.ISA.X86.ExecuteDerBody
import BtcLean.Impl.ISA.X86.ExecuteDerBox
import BtcLean.Impl.ISA.X86.ExecuteDerReject
import BtcLean.Impl.ISA.X86.ExecuteDerReturn
import BtcLean.Impl.ISA.X86.ExecuteEncodingCheck
import BtcLean.Impl.ISA.X86.ExecuteSignatureLength

/-!
  # The encoding checks of btcd on x86-64 for any signature and key

  btcd checks the encoding of the signature under DERSIG. Its other encoding
  checks belong to policy flags, which consensus never sets. The signature and
  the key are arbitrary up to the element limit.

  Checked claims:
  * Every run of the signature check returns nil or the script error of the
    first broken DER rule.
  * Every run of the key check returns nil.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (DerFailure derFault flagWord flagWord_loaded flagWord_tests)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute

set_option maxRecDepth 32768

/-- The error value of an encoding check in two registers: nil, or a script
error in a new heap object. -/
def Outcome (p : Permissions) (H : GoHeap) (fault : Option DerFailure) (tag value : Word)
    (m heap : Memory) : Prop :=
  match fault with
  | none => tag = 0 ∧ value = 0
  | some fault => tag = btcdAMD64ErrorITabBase ∧
      NewError p H value (word fault.code) fault.message.2.1 fault.message.2.2 m heap

/-- The error is new also since an earlier time. -/
theorem Outcome.before {p : Permissions} {H : GoHeap} {fault : Option DerFailure}
    {tag value : Word} {start m heap : Memory} {cost : Nat}
    (h : Outcome p H fault tag value m heap) (grown : H.Grown cost start m) :
    Outcome p H fault tag value start heap := by
  cases fault with
  | none => exact h
  | some fault => exact ⟨h.1, h.2.before grown⟩

namespace Encoding

/-- The frame of both checks and their argument slots. -/
abbrev layout : Layout := ⟨48, 32⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link base : Word}
  {depth d cost off : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {code : Array (BitVec 8)} {flags : Script.Flags} {sig : List UInt8}

/-- Execution before the first flag test. -/
def Begun (base sp g ptr : Word) (flags : Script.Flags) (size : Nat) (t : State) : Prop :=
  Runs (base + 25) sp g t ∧ t.regs 2 = flagWord flags ∧ t.regs 3 = ptr ∧ t.regs 1 = word size

/-- The prologue saves one argument and loads the flags. -/
theorem opening {size : Nat} {ptr : Word} (which : EncodingSite base code off)
    (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (text : Linked p I start (base, code)) (user : Canonical p)
    (run : Runs base (sp + word 48) g s) (at_ : s.regs 3 = ptr) (len : s.regs 1 = word size)
    (flagsAt : Source p H ⟨sp, depth, layout.top⟩ first (s.regs 0) 4)
    (bits : readLE first (s.regs 0) 4 = flagWord flags) :
    CheckedArrives p s fun t => Begun base sp g ptr flags size t ∧
      Kept p H layout sp g depth I start first [(48, 8, link)] 0 t.mem := by
  have guard := h.guard (k := 48) (by decide)
  have low : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat := by
    rw [run.thread]
    change _ < (sp + word 48).toNat
    rw [guard.2]
    omega
  have word_ : readLE s.mem (s.regs 0) 4 = flagWord flags := by
    have eq := h.load flagsAt 0 4 (by decide)
    rw [show s.regs 0 + BitVec.ofNat 64 0 = s.regs 0 from BitVec.add_zero _] at eq
    exact eq.trans bits
  have apart := h.frame.held.apart (off := 0) (n := 72) flagsAt.2.2 (show 72 ≤ 88 by decide)
  obtain ⟨t, path, pc, stack, two, _, three, one, _, _, thread, _, lo, hi, mem_⟩ :=
    which.load (sp := sp) (bits := flagWord flags) (text.now h.frame) text.1
      (by simpa [word] using h.grant user 0 72 (by decide))
      (by rw [run.thread]; exact user.read h.frame.guard.2.1) low run.pc run.stack
      (user.read flagsAt.1) word_
      (by simpa [word] using apart)
  refine ⟨by rw [run.pc]; rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide, t, path,
    ⟨⟨pc, stack, thread.trans run.thread, lo.trans run.low, hi.trans run.high⟩,
    ?_, three.trans at_, one.trans len⟩, ?_⟩
  · rw [two, flagWord_loaded]
  rw [mem_]
  have writes : Changes [(sp + word 40, 8), (sp + word 64, 8)] s.mem
      (encodingWrites s.mem sp s.regs) :=
    (Changes.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _).trans
      (.store (off := 0) (.tail _ (.head _)) (by decide) (BitVec.add_zero _).symm _ _)
  refine h.wrote (k := 0) (rs := [(40, 8), (64, 8)]) writes (Nat.zero_le _) (fun w mem => ?_)
    (of_decide_eq_true rfl) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inr ⟨_, .head _, .refl _⟩
  exact .inr ⟨_, .tail _ (.head _), .refl _⟩

/-- The return with a nil error. -/
theorem nil_back (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (canonical : link.toNat < 2 ^ 47) (user : Canonical p)
    (run : UserSpan p.readable sp 72 → (readLE s.mem (sp + 48) 8).toNat < 2 ^ 47 →
      RunToRet (some p) s fun t => t.pc = readLE s.mem (sp + 48) 8 ∧ t.regs 4 = sp + 56 ∧
        t.regs 5 = readLE s.mem (sp + 40) 8 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
        t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧ t.mem = s.mem ∧ t.regs 0 = 0 ∧
        t.regs 3 = 0) (thread : s.regs 14 = g) (low : s.regs 46 = 0) (high : s.regs 47 = 0) :
    CheckedArrives p s fun t => Runs link (sp + word 56) g t ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      t.mem = s.mem := by
  have link' : readLE s.mem (sp + 48) 8 = link := h.holds (48, 8, link) (.head _)
  obtain ⟨first, t, path, pc, stack, _, th, _, lo, hi, mem_, zero, zero'⟩ :=
    Returns.arrives (run (by simpa [word] using h.get user 0 72 (by decide)) (by rwa [link']))
  exact ⟨first, t, path, ⟨pc.trans link', stack, th.trans thread, lo.trans low, hi.trans high⟩,
    zero, zero', mem_⟩

/-- The three length branches and the content checks give the first broken
rule. -/
theorem classify {ptr : Word} (start_ : Begun btcdAMD64CheckSignatureEncodingBase sp g ptr flags
      (sig.length - 1) s) (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (text : Linked p I start (btcdAMD64CheckSignatureEncodingBase, btcdAMD64CheckSignatureEncoding))
    (user : Canonical p) (bytes : Source p H ⟨sp, depth, layout.top⟩ first ptr sig.length)
    (stored : Stored ptr sig first) (on : flags.derSig = true) (limit : sig.length ≤ 520) :
    CheckedArrives p s fun t => Runs (btcdAMD64CheckSignatureEncodingBase +
      derOffset (DerFailure.classify sig)) sp g t ∧ t.regs 2 = flagWord flags ∧ t.mem = s.mem := by
  obtain ⟨run, two, three, one⟩ := start_
  have code := text.now h.frame
  obtain ⟨here, u, path, pc, regs, _, mem_⟩ := signatureLength (n := sig.length - 1)
    (r := s.regs) (f := s.flags) (fs := s.fsBase) code text.1
    (by rw [two, (flagWord_tests flags).1, on]) one (by omega)
  rw [← run.pc] at path here
  have done (failure : Option DerFailure)
      (at_ : u.pc = btcdAMD64CheckSignatureEncodingBase + derOffset failure) :
      Runs (btcdAMD64CheckSignatureEncodingBase + derOffset failure) sp g u ∧
        u.regs 2 = flagWord flags ∧ u.mem = s.mem := by
    refine ⟨⟨at_, ?_, ?_, ?_, ?_⟩, ?_, mem_⟩ <;> rw [regs]
    exacts [run.stack, run.thread, run.low, run.high, two]
  unfold DerFailure.classify
  by_cases short : sig.length - 1 < 8
  · rw [ite_eq_left short] at pc ⊢
    exact ⟨here, u, path, done _ pc⟩
  rw [ite_eq_right short] at pc ⊢
  by_cases long : 72 < sig.length - 1
  · rw [ite_eq_left long] at pc ⊢
    exact ⟨here, u, path, done _ pc⟩
  rw [ite_eq_right long] at pc ⊢
  have input : DerInput p u.mem (u.regs 3) sig := by
    intro j hj
    have inside : j < sig.length := by omega
    rw [regs, three, mem_]
    refine ⟨(user.read bytes.1).field j 1 (by omega), ?_⟩
    rw [readByte, h.same bytes j inside, stored j inside, DerFailure.value,
      List.getD_eq_getElem _ _ inside]
    apply BitVec.eq_of_toNat_eq
    have small := (sig[j]).toBitVec.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, word, BitVec.toNat_ofNat]
    rfl
  obtain ⟨_, v, more, vpc, vsp, _, vg, _, vlo, vhi, v2, vmem⟩ := checkDerBody (r := u.regs)
    (f := u.flags) (fs := u.fsBase) (m := u.mem) (by rw [mem_]; exact code) text.1 input
    (by omega) (by omega) (by rw [regs]; exact one)
  rw [← pc] at more
  rw [regs] at vsp vg vlo vhi v2
  exact ⟨here, v, path.trans more, ⟨vpc, vsp.trans run.stack, vg.trans run.thread,
    vlo.trans run.low, vhi.trans run.high⟩, v2.trans two, vmem.trans mem_⟩

/-- From the DER rule that fails to the return of its script error. -/
theorem reject {failure : DerFailure} {post : State → Prop}
    (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (needs : Checks p lib H d I start) (deep : 8 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (btcdAMD64CheckSignatureEncodingBase + derOffset (some failure)) sp g s)
    (room : cost + H.charge 24 ≤ H.room first)
    (next : ∀ t, Runs link (sp + word 56) g t →
      Kept p H layout sp g depth I start first [(48, 8, link)] (cost + H.charge 24) t.mem →
      Outcome p H (some failure) (t.regs 0) (t.regs 3) first t.mem → Served p lib post t) :
    Served p lib post s := by
  have user := needs.user
  have some' : 8 ≤ depth := by omega
  have base : sp - 8 + 8 = sp := BitVec.sub_add_cancel _ _
  have shift (k : Nat) : sp - 8 + word (k + 8) = sp + word k := by
    rw [word, word, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc]
    exact congrArg (· + BitVec.ofNat 64 k) base
  have write : UserSpan p.writable (sp - 8) 48 :=
    user.write (h.frame.held.low (k := 8) (n := 48) h.frame.held.write some'
      (show 48 ≤ 8 + 88 by decide))
  have box := derBox (r := s.regs) (f := s.flags) (fs := s.fsBase) (m := s.mem) failure
    (needs.signature.now h.frame) needs.signature.1 write (run.stack.trans base.symm)
  refine Served.block (from_pc run.pc box) fun u ⟨pc, stack, _, thread, _, lo, hi, type, value,
    mem_⟩ => ?_
  have changes : Changes [(sp + word 16, 24)] s.mem
      (DerFailure.localError s.mem (sp - 8) failure.message.2.1 failure) := by
    have low (k : Nat) (fits : k + 8 ≤ 24) (m : Memory) (v : Word) :
        Changes [(sp + word 16, 24)] m (storeLE 8 m (sp - 8 + word (16 + k + 8)) v) := by
      rw [shift]
      exact .store (off := k) (.head _) fits
        (by rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]) m v
    exact ((low 0 (by decide) _ _).trans (low 8 (by decide) _ _)).trans (low 16 (by decide) _ _)
  have h1 := h.wrote (k := 0) (rs := [(16, 24)]) changes (Nat.zero_le _) (fun w mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨_, .head _, .refl _⟩) (of_decide_eq_true rfl) (by decide)
  have fields := DerFailure.localError_fields s.mem (sp - 8) failure.message.2.1 failure
  rw [show sp - 8 + 24 = sp + word 16 from shift 16] at fields
  have at_ : Enters btcdAMD64ConvTBase (btcdAMD64CheckSignatureEncodingBase + derLink failure) sp g
      (DerFailure.localError s.mem (sp - 8) failure.message.2.1 failure) u :=
    ⟨⟨pc, stack, thread.trans run.thread, lo.trans run.low, hi.trans run.high⟩, mem_⟩
  refine h1.box needs.boxes at_ needs.convert deep (by cases failure <;> decide) needs.type
    (type.trans (by decide +kernel)) (value.trans (shift 16)) le_rfl (by decide) fields room
    (of_decide_eq_true rfl) (by decide) fun v run2 h2 new => ?_
  have link' : readLE v.mem (sp + 48) 8 = link := h2.holds (48, 8, link) (.head _)
  refine Served.block (Returns.arrives (derReject (r := v.regs) (f := v.flags) (fs := v.fsBase)
    (m := v.mem) (bp := readLE v.mem (sp + 40) 8) failure (needs.signature.now h2.frame)
    needs.signature.1 (by simpa [word] using h2.get user 0 72 (by decide)) run2.stack rfl link'
    canonical) |> from_pc run2.pc) fun w ⟨pc, stack, _, thread, _, lo, hi, mem_, tag, value⟩ => ?_
  exact next w ⟨pc, stack, thread.trans run2.thread, lo.trans run2.low, hi.trans run2.high⟩
    (by rwa [mem_]) ⟨tag, by rwa [value, mem_]⟩

end Encoding

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {flags : Script.Flags} {sig : List UInt8}

/-- Every run of the key check returns nil. -/
theorem keyEncoding_run {size : Nat}
    (enter : GoEnter p H depth 40 btcdAMD64CheckPubKeyEncodingBase btcdAMD64CheckPubKeyEncoding I
      start s) (needs : Checks p lib H d I start) (deep : 48 ≤ depth) (len : s.regs 1 = word size)
    (flagsAt : Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 0) 4)
    (bits : readLE s.mem (s.regs 0) 4 = flagWord flags) :
    Served p lib (fun t => Back s t ∧ Outcome p H none (t.regs 0) (t.regs 3) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] 0 s.mem t.mem) s := by
  have low : Encoding.layout.frame ≤ depth := deep
  have kept := Kept.opening (L := Encoding.layout) (d := 0) enter deep (by decide)
  have top : s.regs 4 - word 48 + word 48 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 48 + word 56 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs btcdAMD64CheckPubKeyEncodingBase (s.regs 4 - word 48 + word 48) (s.regs 14)
      s := by
    rw [top]
    exact enter.run
  have within := flagsAt.callee (k := 48) (d := 0) (top := 88) enter.frame.held deep le_rfl
  have which : EncodingSite btcdAMD64CheckPubKeyEncodingBase btcdAMD64CheckPubKeyEncoding 252 :=
    .inr ⟨rfl, rfl, rfl⟩
  refine Served.block (Encoding.opening which kept needs.key needs.user run rfl len within bits)
    fun t ⟨⟨run, two, _, _⟩, h⟩ => ?_
  obtain ⟨_, _, strict, witness⟩ := flagWord_tests flags
  have code := needs.key.now h.frame
  refine Served.block (from_pc run.pc (which.skip (r := t.regs) (f := t.flags) (fs := t.fsBase)
    code needs.key.1 ⟨by rwa [two], fun h => absurd h (by decide), fun _ => by rwa [two]⟩))
    fun u ⟨pc, regs, tls, mem_⟩ => ?_
  rw [← mem_] at h
  obtain ⟨_, _, _, tail, exec⟩ := which.regions (needs.key.now h.frame) needs.key.1
  refine Served.block (Encoding.nil_back h enter.canonical needs.user (fun read user => ?_)
    (by rw [regs]; exact run.thread) (by rw [regs]; exact run.low) (by rw [regs]; exact run.high))
    fun v ⟨run, zero, zero', same⟩ => .done ⟨by rwa [up] at run, ⟨zero, zero'⟩, ?_⟩
  · have ret := encodingReturn (r := u.regs) (f := u.flags) (fs := u.fsBase) tail exec read
      (by rw [regs]; exact run.stack) user
    rwa [show btcdAMD64CheckPubKeyEncodingBase + word 252 + 0 = u.pc from
      (BitVec.add_zero _).trans pc.symm] at ret
  rw [same]
  exact Kept.close enter h low

/-- Every run of the signature check returns nil or the script error of the
first broken DER rule. -/
theorem signatureEncoding_run
    (enter : GoEnter p H depth 40 btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding I start s) (needs : Checks p lib H d I start)
    (deep : 56 + d ≤ depth) (len : s.regs 1 = word (sig.length - 1)) (limit : sig.length ≤ 520)
    (flagsAt : Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 0) 4)
    (bits : readLE s.mem (s.regs 0) 4 = flagWord flags)
    (bytes : Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 3) sig.length)
    (stored : Stored (s.regs 3) sig s.mem) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Outcome p H (derFault flags sig) (t.regs 0) (t.regs 3) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] (H.charge 24) s.mem t.mem) s := by
  have low : Encoding.layout.frame ≤ depth := (show 48 ≤ 56 + d by omega).trans deep
  have wide : 48 + (8 + d) ≤ depth := by omega
  have kept := Kept.opening (L := Encoding.layout) (d := 8 + d) enter wide (by decide)
  have top : s.regs 4 - word 48 + word 48 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 48 + word 56 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs btcdAMD64CheckSignatureEncodingBase (s.regs 4 - word 48 + word 48) (s.regs 14)
      s := by
    rw [top]
    exact enter.run
  have within {src : Word} {n : Nat} (h : Source p H ⟨s.regs 4, depth, 40⟩ s.mem src n) :=
    h.callee (k := 48) (d := 8 + d) (top := 88) enter.frame.held wide le_rfl
  have which : EncodingSite btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding
      1313 := .inl ⟨rfl, rfl, rfl⟩
  refine Served.block (Encoding.opening which kept needs.signature needs.user run rfl len
    (within flagsAt) bits) fun t ⟨begun, h⟩ => ?_
  obtain ⟨der, lowS, strict, _⟩ := flagWord_tests flags
  have finish {u : State} {pc : Word} (run : Runs pc (s.regs 4 - word 48) (s.regs 14) u)
      (h : Kept p H Encoding.layout (s.regs 4 - word 48) (s.regs 14) (8 + d) I start s.mem
        [(48, 8, readLE s.mem (s.regs 4) 8)] 0 u.mem)
      (ret : UserSpan p.readable (s.regs 4 - word 48) 72 →
        (readLE u.mem (s.regs 4 - word 48 + 48) 8).toNat < 2 ^ 47 → RunToRet (some p) u _) :
      Served p lib (fun t => Back s t ∧ Outcome p H none (t.regs 0) (t.regs 3) s.mem t.mem ∧
        GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] (H.charge 24) s.mem t.mem) u :=
    Served.block (Encoding.nil_back h enter.canonical needs.user ret run.thread run.low run.high)
      fun v ⟨run, zero, zero', same⟩ => .done ⟨by rwa [up] at run, ⟨zero, zero'⟩, by
        rw [same]
        exact (Kept.close enter h low).weaken (Nat.zero_le _)⟩
  by_cases on : flags.derSig = true
  · rw [derFault, ite_eq_left on]
    refine Served.block (Encoding.classify begun h needs.signature needs.user (within bytes) stored
      on limit) fun u ⟨run, two, mem_⟩ => ?_
    rw [← mem_] at h
    cases kind : DerFailure.classify sig with
    | some failure =>
      rw [kind] at run
      exact Encoding.reject h needs le_rfl enter.canonical run (by omega) fun v run h out =>
        .done ⟨by rwa [up] at run, out, by simpa using Kept.close enter h low⟩
    | none =>
      rw [kind] at run
      refine finish run h fun read user => ?_
      have ret := derReturn (r := u.regs) (f := u.flags) (fs := u.fsBase)
        (needs.signature.now h.frame) needs.signature.1 (by rw [two, lowS]; rfl) read run.stack
        user
      rwa [show btcdAMD64CheckSignatureEncodingBase + 452 = u.pc from run.pc.symm] at ret
  rw [derFault, ite_eq_right on]
  obtain ⟨run, two, _, _⟩ := begun
  have clear : (flagWord flags).getLsbD 6 = false := der.trans (Bool.eq_false_of_not_eq_true on)
  refine Served.block (from_pc run.pc (which.skip (r := t.regs) (f := t.flags) (fs := t.fsBase)
    (needs.signature.now h.frame) needs.signature.1
    ⟨by rwa [two], fun _ => by rw [two]; exact ⟨clear, lowS⟩, fun h => absurd h (by decide)⟩))
    fun u ⟨pc, regs, tls, mem_⟩ => ?_
  rw [← mem_] at h
  obtain ⟨_, _, _, tail, exec⟩ := which.regions (needs.signature.now h.frame) needs.signature.1
  refine finish ⟨pc, by rw [regs]; exact run.stack, by rw [regs]; exact run.thread,
    by rw [regs]; exact run.low, by rw [regs]; exact run.high⟩ h fun read user => ?_
  have ret := encodingReturn (r := u.regs) (f := u.flags) (fs := u.fsBase) tail exec read
    (by rw [regs]; exact run.stack) user
  rwa [show btcdAMD64CheckSignatureEncodingBase + word 1313 + 0 = u.pc from
    (BitVec.add_zero _).trans pc.symm] at ret

end BtcLean.Impl.ISA.X86.SigParse
