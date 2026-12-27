import BtcLean.Impl.ISA.LoopCursor
import BtcLean.Impl.ISA.X86.CheckNeeds
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.MultisigEnv
import BtcLean.Impl.ISA.X86.OpCheckSigWitnessOpcode

/-!
  # The facts of the script loop at the entry of btcd's x86-64 opcodeCheckSig

  The proof of the opcode asks for its inputs in every memory that differs only
  in the depth of the main stack and in the argument slots. All bytes that the
  opcode may not change are inputs here, as for OP_CHECKMULTISIG.

  Checked claims:
  * The facts of the loop give the premises of the opcode if the stack has two
    items, for a legacy script and for a version-zero witness script.
-/

namespace BtcLean.Impl.ISA.X86.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Multisig (seen_source seen_reads)
open BtcLean.Script (SpendContext)

variable {j : Job} {v : Visit} {m heap : Memory} {lib : Library} {ctx : SpendContext}
  {d fee shaFee checkFee askFee wireFee index cost : Nat} {key sig : Item} {rest : List Item}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- The part of the stack that the loop gives to an opcode. -/
abbrev area (j : Job) (v : Visit) : StackArea := ⟨v.a.sp, j.need, 48⟩

/-- The arguments of the call in terms of the loop. -/
abbrev entryArgs (j : Job) (key sig : Item) : SigParse.Args :=
  ⟨key.ptr, word key.cap, sig.ptr, word sig.cap, j.pl.vm⟩

/-- The places that the opcode changes before it reads its inputs. -/
abbrev early (j : Job) (v : Visit) : List (Word × Nat) :=
  [(j.pl.vm + 296, 8), (v.a.sp + 8, 40)]

/-- The kept bytes are inputs of the opcode, also after its first steps. -/
theorem visit_frame (given : Given j v m)
    (eff : GoEffect j.p writerAssert j.H v.a.sp (early j v) cost m heap) :
    GoFrame j.p j.H (area j v) v.g (kept j v m) m heap := by
  have top := given.area.2
  have fr := spared_frame given.frame (input_out given)
  refine (fr.enter given.area.1 (top := 48) (by omega)).after eff fun x mem r one => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact mem.2.2 _ (.head _)
  exact fr.spare (l := 8) (by omega) x mem

/-- The opcode may read a kept field of the engine, and its first steps do not
change it. -/
theorem visit_field (given : Given j v m)
    (eff : GoEffect j.p writerAssert j.H v.a.sp (early j v) 0 m heap) {off n : Nat}
    (fits : off + n ≤ 440)
    (apart : off + n ≤ 296 ∨ 304 ≤ off ∧ off + n ≤ 376 ∨ 384 ≤ off) :
    Source j.p j.H (area j v) heap (j.pl.vm + word off) n ∧
      readLE heap (j.pl.vm + word off) n = readLE m (j.pl.vm + word off) n := by
  have fr := visit_frame given eff
  have vm : Span (kept j v m) (j.pl.vm + word off) n :=
    given.holds.engine_spared given.frame fits apart
  exact ⟨seen_source fr ⟨vm.1, fun i hi =>
    ⟨(given.holds.engine.read.field off n fits).2 i hi, vm.2 i hi⟩⟩,
    Spend.TxRead.Spans.keep fr.same vm⟩

/-- The inputs of the loop are inputs of the opcode. -/
theorem visit_seen (given : Given j v m) : ∀ x, Seen j.p v.I x → Seen j.p (kept j v m) x :=
  fun x s => ⟨s.1, input_kept given x s.2⟩

/-- The memory facts of the call for both script versions. -/
theorem visit_facts (given : Given j v m)
    (needs : CheckNeeds j lib d fee shaFee checkFee askFee wireFee ctx index C)
    (first : key.At j.p v.I m) (second : sig.At j.p v.I m)
    (eff : GoEffect j.p writerAssert j.H v.a.sp (early j v) 0 m heap) :
    OpCheckSig.Facts j.p j.H (area j v) heap (entryArgs j key sig) (cursor j v) j.ctx.flags
        j.ctx.script sig.bytes key.bytes index (C v.I m) ∧
      Spend.TxRead.body heap (j.pl.vm + 8) = ctx.tx.body := by
  have known := needs.known _ _ given.extra
  have fr := visit_frame given eff
  have engine := given.holds.engine
  have untapped : readLE m (j.pl.vm + 424) 8 = 0 := by
    have mode := given.mode
    have ecdsa := needs.ecdsa
    cases kind : j.ctx.sigVersion with
    | tapscript => exact absurd kind ecdsa
    | _ => rw [kind] at mode; exact engine.tap.trans mode.1
  have wide := visit_seen given
  have input {b : Word} {n : Nat} (s : Span (Seen j.p v.I) b n) :
      Source j.p j.H (area j v) heap b n := seen_source fr (s.mono wide)
  have byte : ∀ x, Seen j.p v.I x → heap x = m x := fun x s => fr.same x (wide x s).2
  have field {off n : Nat} (fits : off + n ≤ 440)
      (apart : off + n ≤ 296 ∨ 304 ≤ off ∧ off + n ≤ 376 ∨ 384 ≤ off) :
      Source j.p j.H (area j v) heap (j.pl.vm + word off) n := (visit_field given eff fits apart).1
  have read {off n : Nat} (fits : off + n ≤ 440)
      (apart : off + n ≤ 296 ∨ 304 ≤ off ∧ off + n ≤ 376 ∨ 384 ≤ off) :
      readLE heap (j.pl.vm + word off) n = readLE m (j.pl.vm + word off) n :=
    (visit_field given eff fits apart).2
  have item {x : Item} (at_ : x.At j.p v.I m) :
      Slice (Reads j.p j.H (area j v) heap) heap x.ptr (word x.bytes.length) (word x.cap)
        x.bytes := by
    have size : (word x.cap).toNat = x.cap := by
      have := at_.2.2.2.2
      rw [word, BitVec.toNat_ofNat]
      omega
    exact ⟨rfl, by rw [size]; exact at_.2.2.2, (input at_.1).reads, fun i hi =>
      (byte _ (at_.1.2 i hi)).trans (at_.2.1 i hi)⟩
  have record : Span (Seen j.p v.I) (cursor j v).record 24 := by
    rw [record_at]
    exact engine.record.1
  have row (off : Nat) (fits : off + 8 ≤ 24) :
      readLE heap ((cursor j v).record + word off) 8 =
        readLE m ((cursor j v).record + word off) 8 :=
    Spend.TxRead.Spans.keep byte (record.field off 8 fits)
  have base (b : Word) : b + word 0 = b := BitVec.add_zero _
  have body : Spend.TxRead.body heap (j.pl.vm + 8) = ctx.tx.body :=
    (known.tx.body byte).trans known.body.symm
  have count : Spend.TxRead.count heap (j.pl.vm + 8 + 8) =
      Spend.TxRead.count m (j.pl.vm + 8 + 8) := by
    rw [Spend.TxRead.count, Spend.TxRead.count, BitVec.add_assoc]
    exact congrArg _ (Spend.TxRead.Spans.keep byte (known.tx.header.field 16 8 (by decide)))
  refine ⟨{
    keyAt := item first
    sigAt := item second
    flagsAt := by
      have one := field (off := 0) (n := 4) (by decide) (by decide)
      have two := read (off := 0) (n := 4) (by decide) (by decide)
      rw [base] at one two
      exact ⟨one, two.trans engine.flags⟩
    short := ⟨first.2.2.1, second.2.2.1⟩
    scriptAt := {
      fields := field (off := 128) (n := 48) (by decide) (by decide)
      table := ⟨(read (off := 128) (n := 8) (by decide) (by decide)).trans engine.scripts.1, by
        rw [BitVec.add_assoc]
        exact (read (off := 136) (n := 8) (by decide) (by decide)).trans engine.scripts.2⟩
      place := ⟨by
        rw [BitVec.add_assoc]
        exact (read (off := 152) (n := 8) (by decide) (by decide)).trans engine.index.1, by
        rw [BitVec.add_assoc]
        exact (read (off := 168) (n := 8) (by decide) (by decide)).trans given.holds.separator.1⟩
      span := input record
      slice := by
        have one := row 0 (by decide)
        have two := row 8 (by decide)
        have three := row 16 (by decide)
        obtain ⟨ptr, len, cap⟩ := engine.record.2
        rw [← record_at (v := v)] at ptr len cap
        exact ⟨(congrArg (readLE heap · 8) (base _).symm).trans (one.trans ptr), two.trans len,
          three.trans cap⟩
      bytes := ⟨input engine.code.1, fun i hi =>
        (byte _ (engine.code.1.2 i hi)).trans (engine.code.2 i hi)⟩ }
    fits := cursor_fits given needs.list
    small := engine.size.2.2
    parses := given.parses
    untapped := ⟨field (off := 424) (n := 8) (by decide) (by decide),
      (read (off := 424) (n := 8) (by decide) (by decide)).trans untapped⟩
    tx := (known.tx.kept byte).mono fun _ s => seen_reads fr (wide _ s)
    sized := known.sized.kept byte known.tx
    indexAt := ⟨field (off := 72) (n := 8) (by decide) (by decide),
      (read (off := 72) (n := 8) (by decide) (by decide)).trans known.index.1⟩
    valid := count.symm ▸ known.index.2.2
    cache := ⟨field (off := 88) (n := 8) (by decide) (by decide),
      (read (off := 88) (n := 8) (by decide) (by decide)) ▸ known.cache⟩
    cached := eff.cached (needs.cached m given.enough) }, body⟩

/-- The memory facts of the call for a legacy script. -/
theorem visit_given (given : Given j v m)
    (needs : CheckNeeds j lib d fee shaFee checkFee askFee wireFee ctx index C)
    (base : j.ctx.sigVersion = .base) (bare : ¬Bare v.op)
    (first : key.At j.p v.I m) (second : sig.At j.p v.I m)
    (eff : GoEffect j.p writerAssert j.H v.a.sp (early j v) 0 m heap) :
    OpCheckSig.Given j.p j.H (area j v) heap (entryArgs j key sig) (cursor j v) j.ctx.flags
        j.ctx.script sig.bytes key.bytes index (C v.I m) ∧
      Spend.TxRead.body heap (j.pl.vm + 8) = ctx.tx.body := by
  have mode := given.mode
  rw [base] at mode
  have ⟨facts, body⟩ := visit_facts given needs first second eff
  have ⟨source, same⟩ := visit_field given eff (off := 392) (n := 8) (by decide) (by decide)
  exact ⟨⟨facts, source, same.trans (mode.2.resolve_right bare)⟩, body⟩

/-- The values of the engine for the BIP143 signature hash. -/
theorem visit_witness (given : Given j v m) (kind : j.ctx.sigVersion = .witnessV0)
    (tx : Spend.TxRead.Spans (Seen j.p v.I) m (j.pl.vm + 8))
    (segwit : SegwitGiven j.p lib j.H d wireFee v.I ctx j.pl.vm m)
    (eff : GoEffect j.p writerAssert j.H v.a.sp (early j v) 0 m heap) :
    WitnessInputs j.p j.H (area j v) heap j.pl.vm ctx := by
  have fr := visit_frame given eff
  have mode := given.mode
  rw [kind] at mode
  have wide := visit_seen given
  have byte : ∀ x, Seen j.p v.I x → heap x = m x := fun x s => fr.same x (wide x s).2
  have field {off : Nat} {q : Word → Prop} (fits : off + 8 ≤ 440) (apart : off + 8 ≤ 296 ∨
      304 ≤ off ∧ off + 8 ≤ 376 ∨ 384 ≤ off) (value : q (readLE m (j.pl.vm + word off) 8)) :
      Source j.p j.H (area j v) heap (j.pl.vm + word off) 8 ∧
        q (readLE heap (j.pl.vm + word off) 8) := by
    have ⟨source, same⟩ := visit_field given eff fits apart
    exact ⟨source, same.symm ▸ value⟩
  have cache := (visit_field given eff (off := 96) (n := 8) (by decide) (by decide)).2
  exact {
    program := field (off := 392) (q := (· ≠ 0)) (by decide) (by decide) mode.2.1
    version := field (off := 384) (q := (· = 0)) (by decide) (by decide) mode.2.2
    amount := field (off := 416) (q := (UInt64.ofBitVec · = ctx.amount)) (by decide) (by decide)
      segwit.amount
    cache := field (off := 96) (q := (· ≠ 0)) (by decide) (by decide) segwit.present
    hashes := by
      rw [show readLE heap (j.pl.vm + 96) 8 = readLE m (j.pl.vm + 96) 8 from cache]
      exact segwit.hashes.now (fun x s => seen_reads fr (wide x s)) byte
    lined := segwit.lined.kept byte tx }

end BtcLean.Impl.ISA.X86.CheckSigLoop
