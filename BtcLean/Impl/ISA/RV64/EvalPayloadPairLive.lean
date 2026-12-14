import BtcLean.Impl.ISA.RV64.EvalPayloadPair

/-!
  # Live memory at reader cleanup with two RV64 stack elements

  EvalScript can release its reader even if the last push used only
  a prefix of the buffer. The main stack owns two independent copies.

  Checked claims:
  * The caller, first payload, new array and second payload stay live.
  * The protected set excludes the reader's entire capacity and the
    retired helper frame.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap n k j : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes payload : List UInt8}

/-- The caller keeps both payloads and the 48-byte array. The
reader allocation and expired child frame can be overwritten. -/
def retainedPair (live : Word → Prop) (sp ptr array addr : Word) (n k : Nat)
    (x : Word) : Prop :=
  afterMove (withBuffer live ptr n) array addr 1 k x ∧ 112 ≤ (x - (sp + -112)).toNat

/-- A live range outside the retired frame remains protected. -/
theorem pairPrior (ptr array addr : Word) (n k : Nat) (span : Span live a j)
    (gap : DisjointRead (sp + -112) 112 a j) :
    Span (retainedPair live sp ptr array addr n k) a j :=
  ⟨span.1, fun i hi => ⟨.inl (.inl (.inl (span.2 i hi))), gap i hi⟩⟩

/-- The retired frame has no protected bytes. -/
theorem pairFreeFrame (ptr array addr : Word) (n k : Nat)
    (frame : Span live (sp + -112) 112) :
    Span (fun x => ¬retainedPair live sp ptr array addr n k x) (sp + -112) 112 := by
  refine ⟨frame.1, ?_⟩
  intro i hi h
  have low := h.2
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at low
  omega

/-- Both payloads and both headers stay protected, but the reader
allocation may be released at its capacity, even when the two
payloads have different lengths. -/
theorem pairStorage (frame : Span live (sp + -112) 112)
    (data : Heap.Fresh live p.readable p.writable 0 0 ptr n)
    (reader : Heap.Fresh (withBuffer live ptr n) p.readable p.writable 0 0 dest cap)
    (larger : Heap.Fresh (beforeMove (appending live ptr dest n cap) fresh 1)
      p.readable p.writable 0 0 array 48)
    (last : Heap.Fresh (bothArrays (appending live ptr dest n cap) fresh array 1)
      p.readable p.writable 0 0 addr k) :
    let keep := retainedPair live sp ptr array addr n k
    Span keep ptr n ∧ Span keep array 48 ∧ Span keep addr k ∧
    Span (fun x => ¬keep x) dest cap := by
  have base : Span (beforeMove (appending live ptr dest n cap) fresh 1) (sp + -112) 112 :=
    StackCopy.beforeMove_prior (appendPrior _ _ _ _ frame)
  have old := StackCopy.beforeMove_prior (old := fresh) (count := 1) (bufferLive reader)
  have kept : Heap.Fresh (withBuffer live ptr n) p.readable p.writable 0 0 array 48 :=
    freshPrior larger fun _ h => .inl (.inl h)
  have copy : Heap.Fresh (withBuffer (withBuffer live ptr n) array 48)
      p.readable p.writable 0 0 addr k :=
    freshPrior last fun _ h => h.imp_left (fun hx => .inl (.inl hx))
  refine ⟨⟨data.2.1.1, fun i hi =>
    ⟨.inl (.inl ((bufferLive data).2 i hi)), (data.apart frame).flip i hi⟩⟩,
    ⟨larger.2.1.1, fun i hi =>
      ⟨.inl ((bufferLive kept).2 i hi), (larger.apart base).flip i hi⟩⟩,
    ⟨last.2.1.1, fun i hi =>
      ⟨(bufferLive copy).2 i hi, (last.apart (base.mono fun _ h => .inl h)).flip i hi⟩⟩,
    ⟨reader.2.1.1, ?_⟩⟩
  intro i hi h
  rcases h.1 with (prior | header) | byte
  · exact reader.1.2.2.2 i hi prior
  · exact (Nat.not_lt_of_ge (larger.apart old i hi)) header
  · exact (Nat.not_lt_of_ge (last.apart (old.mono fun _ x => .inl x) i hi)) byte

end BtcLean.Impl.ISA.RV64.Eval.Payload
