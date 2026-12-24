import BtcLean.Impl.ISA.X86.EncodingRun
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.ParserBlocks

/-!
  # ParseBaseSigAndPubkey of btcd on x86-64

  The routine checks the encodings under the script flags and asks whether the
  key and the signature parse. All inputs are arbitrary up to the element
  limit.

  Checked claims:
  * Every run returns the hash type, the script error of the first broken DER
    rule, or the error that reports a failed parse.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (Parsed derFault keyParses parsed signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The Go error value for a result of the parser. -/
def Issue (p : Permissions) (H : GoHeap) (out : Parsed) (tag value : Word) (m heap : Memory) :
    Prop :=
  match out with
  | .encoding failure => Outcome p H (some failure) tag value m heap
  | .malformed => tag = btcdAMD64ErrorStringITabBase ∧ value = btcdAMD64ECDSAParseErrorBase
  | .ready => tag = 0 ∧ value = 0

/-- The error is new also since an earlier time. -/
theorem Issue.before {p : Permissions} {H : GoHeap} {out : Parsed} {tag value : Word}
    {start m heap : Memory} {cost : Nat} (h : Issue p H out tag value m heap)
    (grown : H.Grown cost start m) : Issue p H out tag value start heap := by
  cases out with
  | encoding failure => exact Outcome.before (fault := some failure) h grown
  | malformed => exact h
  | ready => exact h

/-- The later steps of a routine keep the error that a callee returned. -/
theorem Issue.after {p : Permissions} {H : GoHeap} {L : Layout} {sp g : Word} {depth cost : Nat}
    {I : Word → Prop} {start m heap last : Memory} {l : Segwit.Fields} {out : Parsed}
    {tag value : Word} (h : Issue p H out tag value m heap)
    (f : GoFrame p H ⟨sp, depth, L.top⟩ g I start m)
    (k : Kept p H L sp g depth I start heap l cost last) : Issue p H out tag value m last := by
  cases out with
  | encoding failure => exact ⟨h.1, h.2.after f k⟩
  | malformed => exact h
  | ready => exact h

/-- What the parser takes from the heap at most. -/
def parseCost (H : GoHeap) (fee : Nat) : Nat := H.charge 24 + (fee + fee)

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {q : Args} {flags : Script.Flags} {sig key : List UInt8}

/-- Every run of the parser returns its answer. -/
theorem parser_run
    (enter : GoEnter p H depth 64 Parser.here btcdAMD64ParseBaseSigAndPubkey I start s)
    (needs : Needs p lib H d fee I start) (deep : 80 + d ≤ depth) (args : q.At key sig s.regs)
    (inputs : Inputs p H ⟨s.regs 4, depth, 64⟩ s.mem q flags sig key)
    (room : parseCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      (parsed flags sig key = .ready → t.regs 0 = (Legacy.kindOf
        (sig.getLast (List.ne_nil_of_length_pos inputs.filled))).zeroExtend 64) ∧
      Issue p H (parsed flags sig key) (t.regs 3) (t.regs 1) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 56)] (parseCost H fee) s.mem t.mem)
      s := by
  have user := needs.user
  have some' := needs.deep
  have code := needs.code
  have low : Parser.layout.frame ≤ depth := (show 80 ≤ 80 + d by omega).trans deep
  have kept := Kept.opening (L := Parser.layout) (d := d) enter deep (by decide)
  have top : s.regs 4 - word 80 + word 80 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 80 + word 88 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs Parser.here (s.regs 4 - word 80 + word 80) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have inputs' : Inputs p H ⟨s.regs 4 - word 80, d, Parser.layout.top⟩ s.mem q flags sig key :=
    inputs.within enter.frame deep le_rfl
  have filled := inputs.filled
  have few := inputs.short.2
  unfold parseCost at room
  have close {l cost m} (h : Kept p H Parser.layout (s.regs 4 - word 80) (s.regs 14) d I start
      s.mem l cost m) := Kept.close enter h low
  generalize s.regs 4 - word 80 = sp at *
  refine Served.block (Parser.begin kept code user some' run args inputs')
    fun t ⟨m, h0, at0, t0, t3, t1⟩ => ?_
  have k0 := h0.entered at0 some'
  have i0 := inputs'.after k0
  obtain ⟨e, le, checks⟩ := needs.checks
  have inner {src : Word} {n : Nat} {u : State} {base ret : Word} {m : Memory} {l cost}
      (h : Kept p H Parser.layout sp (s.regs 14) d I start s.mem l cost u.mem)
      (at_ : Enters base ret sp (s.regs 14) m u) {dd slots : Nat} (deep : 8 + dd ≤ d)
      (fits : slots ≤ 8 + Parser.layout.top)
      (src_ : Source p H ⟨sp, d, Parser.layout.top⟩ u.mem src n) :
      Source p H ⟨u.regs 4, dd, slots⟩ u.mem src n :=
    Reads.source (src_.reads.mono fun _ => h.lends at_ deep fits)
  refine (signatureEncoding_run (flags := flags) (sig := sig) (d := e)
    (at0.enter h0.frame checks.signature (d := 56 + e) le (by decide) (by decide)) checks le_rfl t1
    (by omega) (by rw [t0]; exact inner k0 at0 le (by decide) i0.flagsAt.1)
    (by rw [t0]; exact i0.flagsAt.2)
    (by rw [t3]; exact inner k0 at0 le (by decide) (Reads.source i0.sigAt.span))
    (by rw [t3]; exact i0.sigAt.bytes)
    (by have := k0.effect.grown.room; omega)).bind fun u ⟨back, out, effect⟩ => ?_
  have h1 := k0.join (k0.rebase.replied at0 some' effect (of_decide_eq_true rfl) (by decide))
  have run1 := at0.back back
  unfold parsed
  cases broken : derFault flags sig with
  | some failure =>
    rw [broken] at out
    refine Served.block (Parser.fail h1 (by field_mem) code user enter.canonical run1 (by
      rw [out.1]
      decide)) fun v ⟨run, _, v3, v1, mem_⟩ => .done ⟨by rwa [up] at run, nofun, ?_, ?_⟩
    · rw [v3, v1, mem_]
      exact out.before k0.effect.grown
    rw [mem_]
    exact (close h1).weaken (by unfold parseCost; omega)
  | none =>
    rw [broken] at out
    refine Served.block (Parser.second h1 code user some' run1 out.1) fun v ⟨at1, v0, v1⟩ => ?_
    have k1 := h1.entered at1 some'
    have i1 := inputs'.after k1
    refine (keyEncoding_run (flags := flags) (size := key.length) (d := e)
      (at1.enter h1.frame checks.key (d := 56 + e) le (by decide) (by decide)) checks (by omega) v1
      (by rw [v0]; exact inner k1 at1 le (by decide) i1.flagsAt.1)
      (by rw [v0]; exact i1.flagsAt.2)).bind fun w ⟨back, out, effect⟩ => ?_
    have h2 := k1.join (k1.rebase.replied at1 some' effect (of_decide_eq_true rfl) (by decide))
    refine Served.block (Parser.third h2 code user some' (at1.back back) out.1)
      fun x ⟨at2, x0, x3, x1⟩ => ?_
    have k2 := h2.entered at2 some'
    have i2 := inputs'.after k2
    obtain ⟨dk, lk, keys⟩ := needs.keys
    have slice {bytes : List UInt8} {src len cap : Word} {u : State} {base ret : Word} {m : Memory}
        {l cost} (h : Kept p H Parser.layout sp (s.regs 14) d I start s.mem l cost u.mem)
        (at_ : Enters base ret sp (s.regs 14) m u) {dd slots : Nat} (deep : 8 + dd ≤ d)
        (fits : slots ≤ 8 + Parser.layout.top)
        (b : RV64.Ecdsa.Slice (Reads p H ⟨sp, d, Parser.layout.top⟩ u.mem) u.mem src len cap
          bytes) :
        RV64.Ecdsa.Slice (Reads p H ⟨u.regs 4, dd, slots⟩ u.mem) u.mem src len cap bytes :=
      { b with span := b.span.mono fun _ => h.lends at_ deep fits }
    refine (keys key x (at2.enter h2.frame needs.keyCode lk (by decide) (by decide))
      (by rw [x0, x3, x1]; exact slice k2 at2 lk (by decide) i2.keyAt) inputs.short.1
      (by have := k2.effect.grown.room; omega)).bind fun y ⟨back, bit, effect⟩ => ?_
    have h3 := k2.join (k2.rebase.replied at2 some' effect (of_decide_eq_true rfl) (by decide))
    have run3 := at2.back back
    cases good : keyParses key with
    | false =>
      rw [good] at bit
      refine Served.block (Parser.no_key h3 code user needs.error enter.canonical run3 bit)
        fun z ⟨run, z3, z1, mem_⟩ => .done ⟨by rwa [up] at run, nofun, ⟨z3, z1⟩, ?_⟩
      rw [mem_]
      exact (close h3).weaken (by unfold parseCost; omega)
    | true =>
      rw [good] at bit
      refine Served.block (Parser.fourth h3 code user some' run3 bit) fun z ⟨at3, z0, z3, z1⟩ => ?_
      have k3 := h3.entered at3 some'
      have i3 := inputs'.after k3
      obtain ⟨ds, ls, signatures⟩ := needs.signatures
      refine (signatures sig.dropLast z
        (at3.enter h3.frame needs.sigCode ls (by decide) (by decide))
        (by
          rw [z0, z3, z1, ← List.length_dropLast]
          exact slice k3 at3 ls (by decide) i3.derAt) (by rw [List.length_dropLast]; omega)
        (by have := k3.effect.grown.room; omega)).bind fun a ⟨back, bit, effect⟩ => ?_
      have h4 := k3.join (k3.rebase.replied at3 some' effect (of_decide_eq_true rfl) (by decide))
      refine Served.block (Parser.answer h4 code user needs.error enter.canonical (at3.back back)
        bit) fun b ⟨run, b0, b3, b1, mem_⟩ => .done ⟨by rwa [up] at run, ?_, ?_, ?_⟩
      · intro ready
        refine b0 ?_
        cases parses : signatureParses sig.dropLast
        · simp [parses] at ready
        rfl
      · cases parses : signatureParses sig.dropLast <;> rw [parses] at b3 b1 <;> exact ⟨b3, b1⟩
      rw [mem_]
      exact (close h4).weaken (by unfold parseCost; omega)

end BtcLean.Impl.ISA.X86.SigParse
