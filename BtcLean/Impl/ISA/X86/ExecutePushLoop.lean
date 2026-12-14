import BtcLean.Impl.ISA.X86.ExecutePushAppend

/-!
  # A checked x86-64 loop over all remaining data pushes

  Induction is on the tokens in execution order. The byte suffix
  at each intermediate state is the one returned by the previous
  read. The depth bound ensures a free slot at every append.

  Checked claims:
  * A bounded sequence can stop with a specified remaining suffix
    or extend the executed prefix through the final return to Step.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

/-- The loop checks a prefix of the remaining pushes, up to depth
1000. Its next byte suffix represents exactly the unexecuted tokens. -/
theorem PushStage.runUntil {later : List Script.Token}
    (stage : PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat tokens rest w)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence rest (more ++ later))
    (depth : tokens.length + more.length ≤ 1000) :
    ∃ out suffix, CheckedTrace p w out ∧ PushControl vm w.mem out.mem ∧
      Spend.PushSequence suffix later ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
        capacity.toNat (tokens ++ more) suffix out := by
  induction more generalizing tokens rest w with
  | nil =>
    exact ⟨w, rest, .refl, ⟨rfl, rfl, rfl⟩, seq, by simpa using stage⟩
  | cons head more ih =>
    rw [List.cons_append] at seq
    cases rest with
    | nil =>
      cases seq.nil_iff.mp rfl
    | cons op tail =>
      obtain ⟨_, suffix, _, eq, read, pos, limit, next⟩ := seq.read
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rw [List.length_cons] at depth
      obtain ⟨_, t, run, first, extended⟩ :=
        stage.appendWith h env images image ctx code free clear
        outside bound (by omega) read pos limit next.parses
      obtain ⟨out, remaining, trace, last, valid, result⟩ := ih extended next (by simp; omega)
      exact ⟨out, remaining, run.trans trace, first.trans last, valid, by simpa using result⟩

/-- When the combined token count fits the stack, the loop reads
and pushes all remaining tokens and returns to Step with the
full stack and no remaining bytes.
The flags, P2SH marker and witness field are preserved as well. -/
theorem PushStage.runWith
    (stage : PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat tokens rest w)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence rest more) (depth : tokens.length + more.length ≤ 1000) :
    ∃ out, CheckedTrace p w out ∧ PushControl vm w.mem out.mem ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
        capacity.toNat (tokens ++ more) [] out := by
  obtain ⟨out, suffix, trace, control, valid, final⟩ :=
    stage.runUntil (more := more) (later := []) h env images image ctx code free clear
      outside bound (by simpa using seq) depth
  rw [valid.nil_iff.mpr rfl] at final
  exact ⟨out, trace, control, final⟩

/-- When the combined token count fits the stack, the loop reads
and pushes all remaining tokens and returns to Step with the
full stack and no remaining bytes. -/
theorem PushStage.run
    (stage : PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
      capacity.toNat tokens rest w)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence rest more) (depth : tokens.length + more.length ≤ 1000) :
    ∃ out, CheckedTrace p w out ∧
      PushStage p live m old fs vm main (r 5) ra (r 14) data index bytes
        capacity.toNat (tokens ++ more) [] out := by
  obtain ⟨out, run, _, record⟩ :=
    stage.runWith h env images image ctx code free clear outside bound seq depth
  exact ⟨out, run, record⟩

end BtcLean.Impl.ISA.X86.Execute
