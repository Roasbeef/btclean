import BtcLean.Impl.ISA.RV64.Parse.WitnessAt

/-!
  # The state of Core's transaction reader between its calls on RV64

  Checked claims:
  * `TxMid.next`: the state survives a step that leaves the locals alone.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

/-- The function has allocated the object at `o` and has read the version `ver`.
The bytes `rest` are left in the stream. -/
structure TxMid (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (heap : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H cell kind v heap
  /-- The saved registers. -/
  frame : ReaderFrame r v heap
  /-- The stream. -/
  feed : StreamAt p H a b size rest heap
  /-- The argument. -/
  pair : PairAt p H (r 10) a heap
  /-- What has changed. -/
  since : Since H [] [(a, 32), (r 2 - 4992#64, 4992)] c m heap
  /-- The address of the vector of inputs. -/
  arg : readLE heap (r 2 - 336#64) 8 = r 2 - 176#64
  /-- The address of the object. -/
  here : readLE heap (r 2 - 328#64) 8 = o
  /-- The address of the shared pointer. -/
  there : readLE heap (r 2 - 320#64) 8 = r 11
  /-- The version. -/
  version : readLE heap (r 2 - 128#64) 4 = ver.toBitVec.setWidth 64

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b o : Word}
  {size c n : Nat} {ver : UInt32} {bs rest rest' : List UInt8} {m heap out : Memory}
  {r u : Nat → Word} {S : List (Word × Nat)}

/-- The state counts from now on. -/
theorem TxMid.rebase (s : TxMid p lib H cell kind v r m a b size o ver c rest heap) :
    TxMid p lib H cell kind v r heap a b size o ver 0 rest heap :=
  { s with since := .refl }

/-- One more step. It leaves the locals that matter alone. -/
theorem TxMid.next (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (step : Since H [] S n heap out) (env : ParseHost p lib H cell kind v out)
    (feed : StreamAt p H a b size rest' out)
    (inside : Covered S [(a, 32), (r 2 - 4992#64, 4992)])
    (one : ∀ q ∈ S, Apart q (r 2 - 128#64, 128)) (two : ∀ q ∈ S, Apart q (r 2 - 336#64, 24)) :
    TxMid p lib H cell kind v r m a b size o ver (c + n) rest' out := by
  have ⟨_, frame, _, pair, since, arg, here, there, version⟩ := s
  have ⟨link, stack, result, sone, stwo, three, four, five, six, seven, eight⟩ := site
  have low := since.owned owns.stack
  have high := step.copy (taken_part low (b := r 2 - 128#64) (k := 128) (by region)) one
  have words := step.copy (taken_part low (b := r 2 - 336#64) (k := 24) (by region)) two
  have saved : Copy heap out (r 2 - 120#64) (r 2 - 120#64) 120 := by
    have := copy_slice (o := 8) (k := 120) high (by decide)
    rwa [show r 2 - 128#64 + BitVec.ofNat 64 8 = r 2 - 120#64 by bv_omega] at this
  refine ⟨env, frame.copied saved, feed, pair.since step ?_, since.inside step inside,
    ?_, ?_, ?_, ?_⟩
  · intro q mem x hit
    obtain ⟨t, own, part⟩ := inside q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl
    · exact eight x (part x hit)
    · exact four x (part x hit)
  · clear high
    rv_fact
  · clear high
    rv_fact
  · clear high
    rv_fact
  · clear words
    rv_fact

end BtcLean.Impl.ISA.RV64.Parse
