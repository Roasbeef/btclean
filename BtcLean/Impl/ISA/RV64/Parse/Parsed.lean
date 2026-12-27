import BtcLean.Impl.ISA.RV64.Parse.FailHost
import BtcLean.Impl.ISA.RV64.Parse.StreamAt

/-!
  # The outcome of a reader of Core on RV64

  A reader takes a value from the stream. The specification has a decoder for
  the same bytes. If the decoder accepts, the reader returns, the value is in
  memory and the stream has the remaining bytes. If the decoder refuses, the
  reader throws.

  Checked claims:
  * `leads_parsed`: the caller of a reader continues with the value, or its own
    run ends with the same failure.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open CoreSha (Back saved)
open Chain Wide

/-- The requests to the allocator that a reader may make for the bytes that it
took from the stream. -/
def cost (bs rest : List UInt8) : Nat := 4 * (bs.length - rest.length)

/-- The outcome of a reader that was entered in `s` with the bytes `bs` in the
stream. Since then it has changed only the ranges `S` and unused bytes. The
decoder of the specification gives `answer`, and `good` says where the value
is. -/
def Parsed {p : Permissions} {α : Type} (H : Heap (Data p)) (s : State) (a b : Word) (size : Nat)
    (S : List (Word × Nat)) (bs : List UInt8) (answer : Option (α × List UInt8))
    (good : α → (Nat → Word) → Memory → Prop) (t : State) : Prop :=
  (∃ x rest, answer = some (x, rest) ∧ Back s t ∧ Since H [] S (cost bs rest) s.mem t.mem ∧
    StreamAt p H a b size rest t.mem ∧ good x t.regs t.mem) ∨ (answer = none ∧ Thrown t)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}
  {a b pc : Word} {size : Nat} {S : List (Word × Nat)} {bs : List UInt8} {α : Type}
  {answer : Option (α × List UInt8)} {good : α → (Nat → Word) → Memory → Prop}
  {post : State → Prop}

/-- A called reader and the rest of its caller. -/
theorem leads_parsed (h : Leads p lib ⟨pc, r, m⟩ (Parsed H ⟨pc, r, m⟩ a b size S bs answer good))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (bad : answer = none → ∀ t, Thrown t → post t)
    (k : ∀ x rest q heap, answer = some (x, rest) → q 2 = r 2 → Keeps saved q r →
      Since H [] S (cost bs rest) m heap → StreamAt p H a b size rest heap → good x q heap →
      Frozen p m heap → Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨pc, r, m⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨x, rest, found, ⟨at_, top, kept⟩, since, feed, out⟩ | ⟨none, thrown⟩, same⟩ := both
  · obtain ⟨_, q, heap⟩ := t
    subst at_
    exact k x rest q heap found top kept since feed out same
  · exact .done (bad none t thrown)

/-- A return through the link register with the caller's registers. -/
theorem parsed_back {x : Word} {u : Nat → Word} {heap : Memory} {y : α} {rest : List UInt8}
    (link : (r 1).toNat % 2 = 0) (at_ : x = r 1) (top : u 2 = r 2) (kept : Keeps saved u r)
    (found : answer = some (y, rest)) (since : Since H [] S (cost bs rest) m heap)
    (feed : StreamAt p H a b size rest heap) (ok : good y u heap) :
    Leads p lib ⟨x &&& 18446744073709551614#64, u, heap⟩
      (Parsed H ⟨pc, r, m⟩ a b size S bs answer good) := by
  refine .done (.inl ⟨y, rest, found, ⟨?_, top, kept⟩, since, feed, ok⟩)
  subst at_
  exact Symbolic.even_target _ link

/-- Call a reader. The names are those of the value, the remaining bytes, the
new registers and the new memory, then of the decoder's answer, the fact that
only writable bytes changed, the bound on the changes, the stream and the
result. The first goals are the conditions of the theorem that are not
settled, then comes the failure, then the rest of the caller. -/
syntax "rv_read " term " with " ident ident ident ident ident ident ident ident rcasesPat : tactic

macro_rules
  | `(tactic| rv_read $spec with $x $rest $q $heap $found $same $since $feed $out) => `(tactic|
    (refine leads_parsed (by apply $spec <;> rv_side) (by assumption) ?_ ?_
     rotate_left
     intro $x $rest $q $heap $found top kept $since $feed out frozen
     have $same := frozen
     rv_settle kept
     try simp only [↓readPut] at top $since:ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain $out := out
     rotate_right))

end BtcLean.Impl.ISA.RV64.Parse
