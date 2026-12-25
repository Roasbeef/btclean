import BtcLean.Impl.ISA.LeafBase
import BtcLean.Impl.ISA.RV64.LoopTapStart
import BtcLean.Impl.ISA.RV64.TapWeight

/-!
  # The new Taproot data as the record of the script path on RV64

  Checked claims:
  * `TapReady.given`: the object that verifyWitnessProgram makes has the annex and the leaf
    hash for the BIP341 signature hash of the tapscript.
  * `TapReady.record`: its other fields are the ones of a run that has not started, with the
    BIP342 budget.
  * `Verified.widen`: the fields that no opcode changes are new inputs, and the loop owns the
    other two.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow witnessBudget_eq)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext tapleafHash witnessSerializedSize)
open BtcLean.Script.Taproot (annex? stripAnnex)

variable {j : Job} {w : Turn} {m heap out : Memory} {wit o link back arr text : Word}
  {I J K : Word → Prop} {witness : List (List UInt8)} {script : List UInt8} {rest : List Item}
  {spend : SpendContext} {most n cap cost size : Nat}

/-- The bytes of the object that no opcode changes. -/
def tapInputs (o : Word) (x : Word) : Prop :=
  Hits (o, 24) x ∨ Hits (o + word 28, 32) x ∨ Hits (o + word 64, 1) x

/-- They lie in the object. -/
theorem tapInputs_part {x : Word} (h : tapInputs o x) : Hits (o, 72) x := by
  rcases h with h | h | h
  · exact Part.head (by decide) x h
  · exact Part.at_ (s := (o, 72)) (word 28) 32 (show 28 + 32 ≤ 72 by decide) x h
  · exact Part.at_ (s := (o, 72)) (word 64) 1 (show 64 + 1 ≤ 72 by decide) x h

/-- The object and the transaction are all that the signature hash of the script reads. -/
theorem TapReady.given (T : TapReady j heap wit witness script o out)
    (B : LeafBase j.p J out j.pl.vm spend most) (null : ¬j.p.readable 0)
    (items : ∀ (i : Nat) (lt : i < witness.length),
      SliceAt (Seen j.p I) heap (wit + word (24 * i)) witness[i])
    (same : ∀ x, I x → J x ∧ out x = heap x) (mine : ∀ x, tapInputs o x → J x)
    (short : ∀ a, annex? witness = some a → (Script.Sighash.serializeScriptCode a).length ≤ most) :
    LeafGiven j.p J out j.pl.vm o spend (annex? witness) (tapleafHash 0xc0 script) most where
  fields := B.fields
  cache := B.cache
  body := B.body
  hash := B.hash
  fits := by have := T.object.1.1; omega
  slice := ⟨by have := T.object.1.1; omega, fun i lt =>
    ⟨T.object.1.2 i (by omega), mine _ (.inl (hits_offset lt))⟩⟩
  plain none := by
    rcases T.data.annex with ⟨_, zero⟩ | ⟨two, less, _⟩
    · exact zero
    · rw [stripAnnex, none] at less
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at less
      omega
  annex a some_ := by
    have long : 2 ≤ witness.length ∧ witness.getLast? = some a := by
      have := (Script.Taproot.annex?_eq_some_iff witness a).mp some_
      exact ⟨this.1, this.2.1⟩
    rcases T.data.annex with ⟨all, _⟩ | ⟨_, _, full, ptr, len, room⟩
    · rw [stripAnnex, some_] at all
      simp only [Option.isSome_some, ite_true, List.length_dropLast] at all
      omega
    have last : witness[witness.length - 1]'(by omega) = a := by
      have := long.2
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have S := items (witness.length - 1) (by omega)
    rw [last] at S
    change SliceAt _ heap (lastRow wit witness.length) a at S
    have some_len : 0 < a.length := by
      refine Nat.pos_of_ne_zero fun zero => full ?_
      rw [S.size, zero]
      rfl
    have kept : ∀ x, Seen j.p I x → out x = heap x := fun x s => (same x s.2).2
    refine ⟨fun zero => null ?_, ⟨len.trans S.size, by rw [room]; exact S.room, ?_, ?_⟩,
      short a some_⟩
    · have := (S.span.2 0 some_len).1
      rw [← ptr, zero] at this
      exact this
    · rw [ptr]
      exact S.span.mono fun x s => ⟨s.1, (same x s.2).1⟩
    · refine Eq.trans ?_ S.bytes
      rw [ptr]
      unfold ShaReply.argument
      congr 1
      funext i
      refine congrArg UInt8.ofBitVec (kept _ (S.span.2 i (lt_of_lt_of_le i.isLt ?_)))
      rw [word, BitVec.toNat_ofNat]
      exact Nat.mod_le _ _
  place := by
    have := T.object.1.field 28 32 (by decide)
    exact ⟨this.1, fun i lt => ⟨this.2 i lt, mine _ (.inr (.inl (hits_offset lt)))⟩⟩
  leaf := by
    refine ShaReply.reads (bytes := (tapleafHash 0xc0 script).bytes) ?_ ?_ fun i lt => ?_
    · rw [(tapleafHash 0xc0 script).2]
      rfl
    · rw [(tapleafHash 0xc0 script).2]
      decide
    · rw [(tapleafHash 0xc0 script).2] at lt
      refine (T.leaf i lt).trans ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
      rfl
  most := B.most

/-- The fields for the opcodes have their first values. -/
theorem TapReady.record (T : TapReady j heap wit witness script o out)
    (items : ∀ (i : Nat) (lt : i < witness.length),
      SliceAt (Seen j.p I) heap (wit + word (24 * i)) witness[i])
    (few : witness.length < 2 ^ 64) (mine : ∀ x, tapInputs o x → J x)
    (small : witnessSerializedSize witness + 50 < 2 ^ 31) (stack : List (List UInt8)) :
    TapHolds j.p J o (.initial stack (witnessSerializedSize witness + 50)) out .tapscript := by
  refine ⟨T.place.1, T.data.position, T.data.budget.trans ?_, ⟨?_, ?_⟩, ?_, T.data.flag⟩
  · refine (witnessBudget_eq (fun i lt => (items i lt).size) (fun x mem => ?_) few
      (by omega)).trans ?_
    · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
      have := (items i lt).room
      omega
    · push_cast
      rfl
  · change 0 ≤ (witnessSerializedSize witness + 50 : Int)
    omega
  · change (witnessSerializedSize witness + 50 : Int) < 2 ^ 31
    omega
  · have := T.object.1.field 64 1 (by decide)
    exact ⟨this.1, fun i lt => ⟨this.2 i lt, mine _ (.inr (.inr (hits_offset lt)))⟩⟩

/-- The loop owns the two fields that an opcode may change. The other fields are inputs. -/
theorem Verified.widen (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (old : j.ctx.sigVersion ≠ .tapscript) (T : TapReady j heap wit witness script o out)
    {more : Nat} {start : Memory}
    (V : Verified (j.tapped o) w back link n cap more J arr text size script rest start out)
    (new : ∀ x, J x → ¬Hits (o, 72) x) :
    Verified (j.tapped o) w back link n cap more (fun x => J x ∨ tapInputs o x) arr text size script
        rest start out ∧
      ∀ q ∈ tapWords o .tapscript,
        GoOwned j.p j.H w.a (fun x => w.I x ∨ J x ∨ tapInputs o x) q.1 q.2 out ∧
          ∀ p, p ∈ stillWords j.pl.vm ∨
            p ∈ cells (j.tapped o).pl w.conds w.room j.ctx.sigVersion → Apart p q := by
  have F := h.frames.frame
  have free : ∀ x, Hits (o, 72) x → ¬j.H.live heap x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact T.free i lt
  have used : ∀ x, Hits (o, 72) x → j.H.live out x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact T.used i lt
  have off : ∀ x, Hits (o, 72) x → w.a.Off x ∧ j.H.Safe w.a.sp out x := fun x hit =>
    ⟨F.used.free_off F.held (free x hit), GoHeap.fresh_safe F.used.whole (free x hit) (used x hit)⟩
  have cells_ : cells (j.tapped o).pl w.conds w.room j.ctx.sigVersion =
      cells j.pl w.conds w.room j.ctx.sigVersion := by
    revert old
    cases j.ctx.sigVersion <;> simp [cells, tapWords, Job.tapped]
  have clear : ∀ x, Hits (o, 72) x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells (j.tapped o).pl w.conds w.room j.ctx.sigVersion → ¬Hits r x := fun x hit r mem =>
    h.ready.fresh_clear (j := j.under 256) (fun was => free x hit (h.spent.grown.live x was))
      (cells_ ▸ mem)
  refine ⟨{ V with
    entry := V.entry.kept fun x mem => ⟨mem.imp_right .inl, rfl⟩
    off := fun x mem => mem.elim (V.off x) fun one => off x (tapInputs_part one)
    clear := fun x mem => mem.elim (V.clear x) fun one => clear x (tapInputs_part one) }, ?_⟩
  have own (k : Nat) (fits : k + 4 ≤ 72)
    (apart : ∀ x, tapInputs o x → 4 ≤ (x - (o + word k)).toNat) :
      GoOwned j.p j.H w.a (fun x => w.I x ∨ J x ∨ tapInputs o x) (o + word k) 4 out ∧
        ∀ p, p ∈ stillWords j.pl.vm ∨
          p ∈ cells (j.tapped o).pl w.conds w.room j.ctx.sigVersion → Apart p (o + word k, 4) := by
    have part : ∀ x, Hits (o + word k, 4) x → Hits (o, 72) x := Part.at_ (s := (o, 72)) (word k) 4
      (by
      rw [word, BitVec.toNat_ofNat]
      change k % 2 ^ 64 + 4 ≤ 72
      omega)
    have read := T.object.1.field k 4 fits
    refine ⟨⟨read, T.object.2.field k 4 fits, ⟨read.1, fun i lt => (off _ (part _
      (hits_offset lt))).2⟩, ⟨read.1, fun i lt => (off _ (part _ (hits_offset lt))).1⟩,
      fun x mem => ?_⟩, fun p mem x one two => clear x (part x two) p mem one⟩
    rcases mem with mem | mem | mem
    · exact Nat.le_of_not_lt fun hit => free x (part x hit) (F.safe x mem).live
    · exact Nat.le_of_not_lt fun hit => new x mem (part x hit)
    · exact apart x mem
  intro q mem
  simp only [tapWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · refine own 24 (by decide) fun x one => ?_
    simp only [tapInputs, Hits, word] at one ⊢
    bv_omega
  · refine own 60 (by decide) fun x one => ?_
    simp only [tapInputs, Hits, word] at one ⊢
    bv_omega

end BtcLean.Impl.ISA.RV64.Loop
