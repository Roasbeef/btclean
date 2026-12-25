import BtcLean.Impl.ISA.RV64.KeyPathOpen

/-!
  # verifyWitnessProgram of btcd for a Taproot key spend on RV64

  This joins the function with verifyTaprootKeySpend. The program has version
  one and 32 bytes, and the witness holds a signature and at most one annex.

  Checked claims:
  * Every run returns nil exactly if checkSchnorrSignature of Script accepts
    the signature under the program.
  * After a nil result the engine holds the Taproot data with the mark that
    the spend succeeds.
  * The other fields of the engine and the inputs of the caller are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools KeySpend spend spendCost spendRun)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot (lastItem annex_item annex_empty)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? annexTag)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {g S link vm wit cap prog o : Word} {D depth e fee most : Nat} {s t : State} {m : Memory}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}

/-- The arguments that the function passes to verifyTaprootKeySpend. -/
def passed (m : Memory) (vm wit : Word) : Nat → Word
  | 8 => readLE m (vm + 104) 8
  | 9 => readLE m (vm + 112) 8
  | 10 => readLE m (vm + 392) 8
  | 11 => readLE m (vm + 400) 8
  | 12 => readLE m (vm + 408) 8
  | 13 => readLE m wit 8
  | 14 => readLE m (wit + 8) 8
  | 15 => readLE m (wit + 16) 8
  | 16 => vm + 8
  | 17 => readLE m (vm + 72) 8
  | 19 => readLE m (vm + 96) 8
  | 20 => readLE m (vm + 88) 8
  | _ => 0

/-- The state after verifyWitnessProgram for a key spend. -/
structure KeyPassed (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm o link : Word) (cost : Nat) (ok : Prop) (m : Memory) (t : State) : Prop where
  /-- The caller continues. -/
  pc : t.pc = link
  /-- Its stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The error is nil exactly if the signature is valid. -/
  verdict : t.regs 10 = 0 ↔ ok
  /-- The frame of the caller, with its inputs unchanged. -/
  frame : GoFrame p H a g I m t.mem
  /-- The assertion cache is valid. -/
  cached : writerAssert.Cached p H t.mem
  /-- The return address that the caller saved is unchanged. -/
  outer : readLE t.mem a.sp 8 = readLE m a.sp 8
  /-- The heap that was spent. -/
  grown : H.Grown cost m t.mem
  /-- The Taproot data can be read, and lies outside the engine and the inputs. -/
  object : Span p.readable o 72 ∧ o.toNat % 8 = 0 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440 ∧
    ∀ x, I x → 72 ≤ (x - o).toNat
  /-- The engine holds it. -/
  held : readLE t.mem (vm + 424) 8 = o
  /-- After a nil error it has the mark that the spend succeeds. -/
  marked : t.regs 10 = 0 → readLE t.mem (o + 64) 1 = 1
  /-- The other fields of the engine are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 424 ∨ 432 ≤ off →
    readLE t.mem (vm + word off) k = readLE m (vm + word off) k

/-- From the new object every run calls the Schnorr check once and returns its
verdict. -/
theorem checkRun (h : Filled p H S g D I vm o wit cap link 1 m t)
    (code : Linked p I m (verify, btcdRV64VerifyWitnessProgram))
    (spendCode : Linked p I m (spend, btcdRV64VerifyTaprootKeySpend))
    (tools : BuildTools p lib H depth I m e fee most) (deep : 8 ≤ e ∧ e + 1072 ≤ D)
    (f : GoFrame p H ⟨S, D, 40⟩ g I m m)
    (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 m) (align : vm.toNat % 8 = 0)
    (rows : Span (fun x => p.readable x ∧ I x) wit 24) (rowsAligned : wit.toNat % 8 = 0)
    (even : link &&& ~~~1 = link)
    (args : KeySpend p (Wide I vm) m (passed m vm wit) ctx witness key sig most)
    (left : H.charge 72 + spendCost H fee (annex? witness) ≤ H.room m) :
    Served p lib (KeyPassed p H ⟨S, D, 40⟩ g I vm o link
      (H.charge 72 + spendCost H fee (annex? witness))
      (ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()) m) t := by
  have fw := h.frame
  have wideIn : ∀ x, I x → Wide I vm x := fun _ => .inl
  have toAll : ∀ x, Wide I vm x → (I x ∨ Inner vm 440 x) ∨ Inner o 72 x := fun x mem =>
    .inl (mem.imp_right fun h => Nat.lt_trans h (by decide))
  have codeW := code.move (J := fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x)
    (fun x mem => toAll x (wideIn x mem)) fun x mem => h.same x (wideIn x mem)
  have low (off : Nat) (fits : off + 8 ≤ 424) :
      readLE t.mem (vm + word off) 8 = readLE m (vm + word off) 8 := by
    refine Taproot.read_kept h.same (Span.mono ?_ fun x mem => mem)
    refine ⟨by have := (own.read.field off 8 (by omega)).1; omega, fun i hi => .inr ?_⟩
    change (vm + word off + word i - vm).toNat < 424
    dsimp only [word]
    bv_omega
  have row (off : Nat) (fits : off + 8 ≤ 24) :
      readLE t.mem (wit + word off) 8 = readLE m (wit + word off) 8 :=
    Taproot.read_kept h.same ((rows.mono fun _ h => .inl h.2).field off 8 fits)
  have row0 := row 0 (by decide)
  rw [show wit + word 0 = wit from BitVec.add_zero _] at row0
  refine .block (from_pc h.pc (callRun (codeW.now fw) code.1 own.read align
    (rows.mono fun _ h => h.1) rowsAligned h.args.1 h.args.2.1 h.args.2.2.1))
    fun u ⟨upc, u1, u2, u27, u10, u11, u12, u13, u14, u15, u16, u17, u8, u9, u19, u20, um⟩ => ?_
  replace u2 := u2.trans h.stack
  replace u27 := u27.trans h.thread
  have argsU : KeySpend p (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x) u.mem u.regs ctx
      witness key sig most := by
    refine args.kept (fun x mem => (congrFun um x).trans (h.same x mem)) toAll ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨u10.trans (low 392 (by decide)), u11.trans (low 400 (by decide)),
      u12.trans (low 408 (by decide)), u13.trans row0, u14.trans (row 8 (by decide)),
      u15.trans (row 16 (by decide)), u16, u17.trans (low 72 (by decide)),
      u8.trans (low 104 (by decide)), u9.trans (low 112 (by decide)),
      u19.trans (low 96 (by decide)), u20.trans (low 88 (by decide))⟩
  have sameU : ∀ x, I x → u.mem x = m x := fun x mem =>
    (congrFun um x).trans (h.same x (wideIn x mem))
  have room := h.grown.room
  refine (spendRun (D := D - 384) (tools.carry (fun x mem => toAll x (wideIn x mem)) sameU
    (by omega)) (spendCode.move (fun x mem => toAll x (wideIn x mem)) sameU) argsU upc
    (by rw [u2, u27, um]; exact fw.enter le_rfl (by dsimp only; decide))
      (by rw [um]; exact h.cached)
    (by omega) (by rw [u1]; decide) (by rw [um]; omega)).bind ?_
  rintro w ⟨⟨w1, w2, w27⟩, verdict, effect⟩
  rw [um, u2] at effect
  replace w1 := w1.trans u1
  replace w2 := w2.trans u2
  replace w27 := w27.trans u27
  -- The frame, the engine and the object after the call.
  have f4 := fw.after effect fun x mem q one => by
    obtain rfl := List.mem_singleton.mp one
    exact fw.spare (l := 8) (n := 104) (show 112 ≤ 424 by decide) x mem
  have slot (off : Nat) (apart : 112 ≤ off) (fits : off + 8 ≤ 424) :
      readLE w.mem (S - word 384 + word off) 8 = readLE t.mem (S - word 384 + word off) 8 :=
    effect.read (fw.slot (off := off) fits) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact fw.clear (l := 8) (n := 104) (.inl apart) fits (show 112 ≤ 424 by decide)
  have base : readLE w.mem (S - word 384) 8 = link := by
    have k := effect.read (fw.slot (off := 0) (k := 8) (show 8 ≤ 424 by decide)) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact fw.clear (l := 8) (n := 104) (.inr le_rfl) (show 8 ≤ 424 by decide)
        (show 112 ≤ 424 by decide)
    rw [show S - word 384 + word 0 = S - word 384 from BitVec.add_zero _] at k
    exact k.trans h.slots.2.1
  have saved := (slot 392 (by decide) (by decide)).trans h.slots.1
  have outer := (slot 384 (by decide) (by decide)).trans h.slots.2.2
  have engine (off k : Nat) (fits : off + k ≤ 440) :
      readLE w.mem (vm + word off) k = readLE t.mem (vm + word off) k :=
    f4.read ((inner own.read.1 fits).mono fun _ => .inl)
  have held := (engine 424 8 (by decide)).trans h.held
  have new := h.new.after effect.grown
  have total : H.Grown (H.charge 72 + spendCost H fee (annex? witness)) m w.mem :=
    h.grown.trans effect.grown
  have same : ∀ x, I x → w.mem x = m x := fun x mem =>
    (f4.same x (toAll x (wideIn x mem))).trans (h.same x (wideIn x mem))
  have top : S - word 384 + word 384 = S := BitVec.sub_add_cancel _ _
  rw [top] at outer
  have field (off k : Nat) (fits : off + k ≤ 440) (part : off + k ≤ 424 ∨ 432 ≤ off) :
      readLE w.mem (vm + word off) k = readLE m (vm + word off) k := by
    refine (engine off k fits).trans ?_
    rcases part with part | part
    · refine Taproot.read_kept h.same ⟨by have := (own.read.field off k fits).1; omega,
        fun i hi => .inr ?_⟩
      change (vm + word off + word i - vm).toNat < 424
      dsimp only [word]
      bv_omega
    exact h.final off k part fits
  have gap : DisjointRead o 72 (S - word 384) 424 := by
    have k := (h.new.frame fw (off := 0) (l := 424) le_rfl).flip
    rwa [show S - word 384 + word 0 = S - word 384 from BitVec.add_zero _] at k
  have marks : ∀ x, I x → 72 ≤ (x - o).toNat := h.new.apart
  have heldNat : readLE w.mem (vm + 424) 8 = o := held
  by_cases nil : w.regs 10 = 0
  · refine RV64.Served.block (from_pc w1 (acceptRun (codeW.now f4) code.1
      (fun i hi => h.new.apart _ (code.2.1.2 i hi)) (f4.held.base f4.held.read) f4.aligned
      own.read align h.new.write h.place.1 gap w2 nil saved heldNat base even))
      fun x ⟨xpc, x2, x27, x10, xm⟩ => .done ?_
    have ch : Changes [(o, 72)] w.mem x.mem := by
      rw [xm]
      exact .store (off := 64) (List.mem_singleton_self _) (by decide) rfl _ _
    have e : GoEffect p writerAssert H (S - word 384) [(o, 72)] 0 w.mem x.mem :=
      new.own (List.mem_singleton_self _) ch
    have last : ∀ x', I x' → x.mem x' = m x' := fun y mem =>
      (ch y fun q one => by
        obtain rfl := List.mem_singleton.mp one
        exact marks y mem).trans (same y mem)
    have rest (off k : Nat) (fits : off + k ≤ 440) :
        readLE x.mem (vm + word off) k = readLE w.mem (vm + word off) k :=
      ch.read (.single (h.place.2.2.field off k fits))
    refine ⟨xpc, x2.trans top, x27.trans w27, by rw [x10, ← verdict, nil], ?_,
      e.cached (effect.cached h.cached), ?_, by simpa using total.trans e.grown,
      ⟨h.new.read, h.place.1, h.place.2.1, h.place.2.2, marks⟩,
      (rest 424 8 (by decide)).trans held, fun _ => ?_,
      fun off k fits part => (rest off k fits).trans (field off k fits part)⟩
    · exact f.grow (by simpa using total.trans e.grown) last
    · refine (ch.read (.single ?_)).trans outer
      have k := gap.field 384 8 (by decide)
      rwa [show S - word 384 + BitVec.ofNat 64 384 = S from top] at k
    rw [xm]
    simp [readLE, storeLE]
  refine RV64.Served.block (from_pc w1 (rejectRun (codeW.now f4) code.1 (f4.held.base f4.held.read)
    f4.aligned w2 nil base even)) fun x ⟨xpc, x2, x27, x10, x11, xm⟩ => .done ?_
  rw [← xm] at total same outer held field
  exact ⟨xpc, x2.trans top, x27.trans w27, by rw [x10]; exact verdict, f.grow total same,
    by rw [xm]; exact effect.cached h.cached, outer, total,
      ⟨h.new.read, h.place.1, h.place.2.1, h.place.2.2, marks⟩, held,
    fun zero => absurd (x10.symm.trans zero) nil, field⟩

/-- The last of two items is the annex of the witness. -/
private theorem annexOf {row wit : Word} {a : List UInt8}
    (last : Taproot.WitnessLast (fun x => p.readable x ∧ Wide I vm x) m row witness)
    (table : readLE m (row + 64) 8 = wit) (two : witness.length = 2)
    (annex : annex? witness = some a) :
    ∃ data len cap, AnnexAt p I m vm wit data len cap := by
  obtain ⟨bytes, final⟩ : ∃ bytes, witness.getLast? = some bytes := by
    cases list : witness.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at list; simp [list] at two
    | some bytes => exact ⟨bytes, rfl⟩
  have pos : 0 < bytes.length := by
    rcases bytes with - | ⟨b, rest⟩
    · rw [annex_empty final] at annex
      cases annex
    exact Nat.succ_pos _
  rw [annex_item (by omega) final pos] at annex
  have tag : bytes[0] = annexTag := by
    by_contra no
    rw [ite_eq_right no] at annex
    cases annex
  have item := last.item bytes (by omega) final
  have at_ : lastItem m row witness = wit + 24 := by
    rw [lastItem, table, two]
    rfl
  rw [at_] at item
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by
      have := item.room
      have := (readLE m (wit + 24 + 16) 8).isLt
      omega)
  refine ⟨_, _, _, ⟨rfl, rfl, rfl⟩, fun zero => ?_, ?_, ?_⟩
  · have size := item.size
    rw [BitVec.add_assoc] at size
    have none : (word bytes.length).toNat = 0 := congrArg BitVec.toNat (size.symm.trans zero)
    omega
  · have h := item.span.field 0 1 pos
    rwa [show readLE m (wit + 24) 8 + BitVec.ofNat 64 0 = readLE m (wit + 24) 8 from
      BitVec.add_zero _] at h
  have eq := congrArg (·[0]?) item.bytes
  simp only [ShaReply.argument, List.getElem?_ofFn, small, pos, dite_true,
    List.getElem?_eq_getElem pos, Option.some.injEq, tag] at eq
  have byte : m (readLE m (wit + 24) 8) = 0x50 := by
    have h := congrArg UInt8.toBitVec eq
    simpa [annexTag] using h
  generalize readLE m (wit + 24) 8 = data at byte ⊢
  simp [readLE, byte]

/-- The heap that the function takes for a key spend. -/
def keyCost (H : GoHeap) (fee : Nat) (annex : Option (List UInt8)) : Nat :=
  H.charge 72 + spendCost H fee annex

/-- Every run of verifyWitnessProgram for a key spend returns nil exactly if
Script accepts the signature under the program. -/
theorem keyRun {row : Word} (code : Linked p I s.mem (verify, btcdRV64VerifyWitnessProgram))
    (spendCode : Linked p I s.mem (spend, btcdRV64VerifyTaprootKeySpend))
    (tools : BuildTools p lib H depth I s.mem e fee most) (pc : s.pc = verify)
    (f : GoFrame p H ⟨S, D, 40⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 s.mem) (align : vm.toNat % 8 = 0)
    (deep : 8 ≤ e ∧ e + 1072 ≤ D) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (even : link &&& ~~~1 = link)
    (entry : s.regs 10 = vm ∧ s.regs 11 = wit ∧ s.regs 12 = word witness.length ∧
      s.regs 13 = cap)
    (program : readLE s.mem (vm + 392) 8 = prog ∧ readLE s.mem (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE s.mem (vm + 384) 8 = 1)
    (plain : readLE s.mem (vm + 82) 1 = 0) (active : readLE s.mem vm 4 &&& 65536 ≠ 0)
    (rows : Span (fun x => p.readable x ∧ I x) wit (24 * witness.length))
    (rowsAligned : wit.toNat % 8 = 0)
    (shape : witness.length = 1 ∨ witness.length = 2 ∧ ∃ a, annex? witness = some a)
    (args : KeySpend p (Wide I vm) s.mem (passed s.mem vm wit) ctx witness key sig most)
    (at_ : TxRead.entry s.mem (vm + 8 + 8) ctx.index = row)
    (table : readLE s.mem (row + 64) 8 = wit)
    (left : keyCost H fee (annex? witness) ≤ H.room s.mem) :
    Served p lib (fun t => ∃ o, KeyPassed p H ⟨S, D, 40⟩ g I vm o link
      (keyCost H fee (annex? witness))
      (ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()) s.mem t) s := by
  unfold keyCost at left ⊢
  have some' : 0 < witness.length := by omega
  obtain ⟨data, len, room, last⟩ : ∃ data len room, witness.length = 1 ∨
      witness.length = 2 ∧ AnnexAt p I s.mem vm wit data len room := by
    rcases shape with one | ⟨two, a, annex⟩
    · exact ⟨0, 0, 0, .inl one⟩
    have at' := args.witnessAt
    change Taproot.WitnessLast _ _ (TxRead.entry s.mem (vm + 8 + 8) ctx.index) _ at at'
    rw [at_] at at'
    obtain ⟨data, len, room, h⟩ := annexOf at' table two annex
    exact ⟨data, len, room, .inr ⟨two, h⟩⟩
  have kept : Kept p I s.mem vm wit witness.length 1 data len room := by
    rcases last with one | ⟨two, annex⟩
    · exact .inl ⟨one, rfl⟩
    rw [two]
    exact annex.kept
  refine contextRun code tools pc f cached own align (by omega) stack thread ret entry program
    some_ version plain active rows rowsAligned some' kept (by omega) fun t o h => ?_
  refine (checkRun h code spendCode tools deep f own align
    (by simpa using rows.field 0 24 (by omega)) rowsAligned even args left).mono
    fun u done => ⟨o, done⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
