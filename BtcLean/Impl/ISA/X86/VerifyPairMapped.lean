import BtcLean.Impl.ISA.X86.VerifyPairTest

/-!
  # Executable images across the two x86-64 pushes

  The second reader may reuse its allocation or replace it.
  The old singleton array is released after the second insertion.

  Checked claims:
  * The verifier and template images remain mapped through both
    insertions, all runtime transitions and the checked RET.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

variable {err dest array address cursor : Word} {payload rest : List UInt8}
  {item : Script.Token} {next : UInt8}

open Eval.Payload (readerSpan textAway pairPrior appending withBuffer keeping)

private theorem appendMapped {w : State} {code : Array (BitVec 8)} {k cap : Nat}
    (run : Eval.Payload.ViaAppend p live response base move low fresh ptr dest
      array address n k cap s w)
    (mapped : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code w.mem := by
  obtain ⟨_, _, _, ⟨_, copied, ⟨_, alloc, data⟩, transfer, trace⟩, _,
    ⟨_, request, _, resume⟩, last, _, step⟩ := run
  have initial : Span (appending live fresh ptr dest n cap) a code.size :=
    span.mono fun _ h => .inl (.inl (.inl h))
  have both : Span (withBuffer (appending live fresh ptr dest n cap) array (48 * 1))
      a code.size := initial.mono fun _ h => .inl h
  have before := data.mapped (alloc.mapped mapped ex initial) ex both
  have after : Mapped a code copied.mem := by
    unfold StackCopy.ViaCopy at transfer
    split at transfer
    · exact Eval.preserve transfer before ex
    obtain ⟨_, ⟨_, path, _, _, _, _, _, _, held, _⟩, more⟩ := transfer
    exact Eval.preserve more (held.2.2.2.2.mapped both (Eval.preserve path before ex)) ex
  have start := Eval.preserve (trace.trans request.1) after ex
  have keep : Span (keeping live ptr dest n cap) a code.size :=
    span.mono fun _ h => .inl (.inl h)
  exact Eval.preserve (last.tail step)
    (resume.2.2.2.2.mapped (StackCopy.afterMove_prior keep) start) ex

/-- Live executable text survives both reader calls, both stack
insertions, the last reader release and the interpreter return. -/
theorem PairPushed.mapped {code : Array (BitVec 8)}
    (h : PairPushed p live response bias move sp low fs err
      ptr dest array address bytes payload s t)
    (write : UserSpan p.writable (low + 16) 120)
    (mapped : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, start, trace, _, append, _⟩, del, path, _, step⟩ := h.1
  obtain ⟨_, _, _, _, first, insertion, _, _, _, prior, _, invoke, _, second⟩ := start
  unfold Eval.Payload.Allocated at first
  have gap := textAway write ex
  have text := readerSpan span (Output.narrow gap (by decide))
  have copied := insertion.mapped (first.mapped mapped ex text) ex span
  have loaded := second.mapped (Eval.preserve (prior.trans invoke) copied ex) ex
    (text.mono fun _ h => ⟨.inl (.inl h.1), h.2⟩)
  have done := appendMapped append (Eval.preserve trace loaded ex) ex span
  have protectedCode := pairPrior ptr array address bytes.length payload.length span
    (Output.narrow gap (by decide))
  exact Eval.preserve (path.tail step) (del.mapped done ex protectedCode) ex

end BtcLean.Impl.ISA.X86.Verify
