import BtcLean.Impl.ISA.X86.StackReads
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # Long runs of stores to the frame on x86-64

  After many stores the memory is a long term, and each load repeats it. A
  proof that needs only a condition on the memory can forget the stored values.

  Checked claims:
  * After a store to the frame the code goes on for every memory that meets the
    condition and differs from the first one only in the listed ranges.
-/

namespace BtcLean.Impl.ISA.X86.StackReads

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {depth size above k : Nat} {sp base o v w pc fs : Word}
  {image : Array (BitVec 8)} {m heap : Memory} {os : List (Word × Nat)} {r : Nat → Word}
  {f : Flags} {post : State → Prop} {J : Memory → Prop}

/-- A store to the frame. The proof keeps only the condition `J`. -/
theorem hold (room : StackRoom p depth size above sp)
    (done : Changes (spots sp os) m heap) (code : Mapped base image heap)
    (ex : UserSpan p.executable base image.size)
    (fit : (o + BitVec.ofNat 64 depth).toNat + k ≤ depth + size)
    (listed : ∃ r ∈ os, (o - r.1).toNat + k ≤ r.2) (now : J (storeLE k heap (sp + o) v))
    (run : ∀ out, Changes (spots sp os) m out → Mapped base image out → J out →
      CheckedArrives p ⟨pc, r, f, out, fs⟩ post) :
    UserSpan p.writable (sp + o) k ∧ CheckedArrives p ⟨pc, r, f, storeLE k heap (sp + o) v, fs⟩
      post :=
  store_next code ex (room.store o k fit) fun code => run _ (spot done o listed) code now

/-- The same for a store at the stack pointer. -/
theorem holdTop (room : StackRoom p depth size above sp)
    (done : Changes (spots sp os) m heap) (code : Mapped base image heap)
    (ex : UserSpan p.executable base image.size)
    (fit : (0 + BitVec.ofNat 64 depth).toNat + k ≤ depth + size)
    (listed : ∃ r ∈ os, (0 - r.1).toNat + k ≤ r.2) (now : J (storeLE k heap sp v))
    (run : ∀ out, Changes (spots sp os) m out → Mapped base image out → J out →
      CheckedArrives p ⟨pc, r, f, out, fs⟩ post) :
    UserSpan p.writable sp k ∧ CheckedArrives p ⟨pc, r, f, storeLE k heap sp v, fs⟩ post :=
  store_next code ex (room.storeTop k fit) fun code => run _ (spotTop done listed) code
    now

/-- The same for a store of sixteen bytes. -/
theorem holdPair {q : Word} (room : StackRoom p depth size above sp)
    (done : Changes (spots sp os) m heap) (code : Mapped base image heap)
    (ex : UserSpan p.executable base image.size)
    (fit : (o + BitVec.ofNat 64 depth).toNat + 16 ≤ depth + size)
    (listed : (∃ r ∈ os, (o - r.1).toNat + 8 ≤ r.2) ∧ ∃ r ∈ os, (q - r.1).toNat + 8 ≤ r.2)
    (next : q = o + 8#64) (now : J (storeLE 8 (storeLE 8 heap (sp + o) v) (sp + q) w))
    (run : ∀ out, Changes (spots sp os) m out → Mapped base image out → J out →
      CheckedArrives p ⟨pc, r, f, out, fs⟩ post) :
    UserSpan p.writable (sp + o) 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 heap (sp + o) v) (sp + q) w, fs⟩ post :=
  vector_next code ex (room.store o 16 fit)
    (fun code => run _ (spot (spot done o listed.1) q listed.2) code now)
    (by rw [next, BitVec.add_assoc])

/-- A load before a store. -/
theorem load {a : Word} {n : Nat} {rest : Prop} (own : UserSpan p.readable a n) (next : rest) :
    UserSpan p.readable a n ∧ rest := ⟨own, next⟩

/-- Run a block and settle its loads. The facts are those of `x86_walk`. -/
macro "x86_loads " code:ident room:ident "[" facts:Lean.Parser.Tactic.simpLemma,* "]"
    joins:num* : tactic => `(tactic| (
  x86_block $code $joins*
  try x86_norm [$facts,*]
  repeat with_reducible refine StackReads.load (by stack_access $room) ?_))

/-- Settle a store to the frame and forget the stored value. The names are the
stack, the changes so far, the mapped code, the access to it and the condition
on the memory. The term proves the condition after the store. Then run the next
block and settle its loads. -/
macro "x86_hold " room:ident done:ident code:ident ex:ident fact:ident "with"
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" joins:num* " := " now:term : tactic => `(tactic| (
  first
    | refine StackReads.hold $room $done $code $ex (by decide) (by decide) $now ?_
    | refine StackReads.holdTop $room $done $code $ex (by decide) (by decide) $now ?_
    | refine StackReads.holdPair $room $done $code $ex (by decide) (by decide) rfl $now ?_
  clear $code $done $fact
  intro _ $done:ident $code:ident $fact:ident
  x86_loads $code $room [$facts,*] $joins*))

end BtcLean.Impl.ISA.X86.StackReads
