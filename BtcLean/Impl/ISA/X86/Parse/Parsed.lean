import BtcLean.Impl.ISA.RV64.Parse.Parsed
import BtcLean.Impl.ISA.X86.Parse.FailHost

/-!
  # The outcome of a reader of Core on x86-64

  A reader takes a value from the stream. The specification has a decoder for
  the same bytes. If the decoder accepts, the reader returns, the value is in
  memory and the stream has the remaining bytes. If the decoder refuses, the
  reader throws.

  Checked claims:
  * `leads_parsed`: the caller of a reader continues with the value, or its own
    run ends with the same failure.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since)
open BtcLean.Impl.ISA.RV64.Parse (cost StreamAt)
open BtcLean.Impl.ISA.Symbolic
open CoreSha (Back)
open Chain Wide

/-- The outcome of a reader that was entered in `s` with the bytes `bs` in the
stream. Since then it has changed only the ranges `S` and unused bytes, and it
has used at most `w` units of the allocator for each byte that it took. The
decoder of the specification gives `answer`, and `good` says where the value
is. -/
def Parsed {p : Permissions} {α : Type} (H : Heap (UserData p)) (w : Nat) (s : State) (a b : Word)
    (size : Nat) (S : List (Word × Nat)) (bs : List UInt8) (answer : Option (α × List UInt8))
    (good : α → (Nat → Word) → Memory → Prop) (t : State) : Prop :=
  (∃ x rest, answer = some (x, rest) ∧ rest.length ≤ bs.length ∧ Back s t ∧
    Since H [] S (cost w bs rest) s.mem t.mem ∧ StreamAt (user p) H a b size rest t.mem ∧
    good x t.regs t.mem) ∨ (answer = none ∧ Thrown t)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r : Nat → Word} {f g : Flags} {a b pc fs : Word} {size w : Nat} {S : List (Word × Nat)}
  {bs rest : List UInt8} {α : Type} {answer : Option (α × List UInt8)}
  {good : α → (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- The effect of the stores since an earlier memory. -/
theorem leads_since (own : ∀ q ∈ S, H.Owned m q.1 q.2) (changes : Changes S m heap)
    (k : Since H [] S 0 m heap → Leads p lib ⟨pc, r, f, heap, fs⟩ post) :
    Leads p lib ⟨pc, r, f, heap, fs⟩ post := k (.changes changes own)

/-- A called reader and the rest of its caller. -/
theorem leads_parsed
    (h : Leads p lib ⟨pc, r, f, m, fs⟩ (Parsed H w ⟨pc, r, f, m, fs⟩ a b size S bs answer good))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (bad : answer = none → ∀ t, Thrown t → post t)
    (k : ∀ x rest q g heap, answer = some (x, rest) → rest.length ≤ bs.length → q 4 = r 4 + 8#64 →
      Keeps saved q r → Forward q → Since H [] S (cost w bs rest) m heap →
      StreamAt (user p) H a b size rest heap → good x q heap → Frozen (user p) m heap →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨pc, r, f, m, fs⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨x, rest, found, less, ⟨at_, top, kept, tls, df⟩, since, feed, out⟩ | ⟨none, thrown⟩,
    same⟩ := both
  · obtain ⟨_, q, g, heap, seg⟩ := t
    change seg = fs at tls
    subst at_
    subst tls
    exact k x rest q g heap found less top kept df since feed out same
  · exact .done (bad none t thrown)

/-- The state behind a return instruction with the caller's registers. -/
theorem parsed_back {x : Word} {u : Nat → Word} {y : α} (at_ : x = readLE m (r 4) 8)
    (top : u 4 = r 4 + 8#64) (kept : Keeps saved u r) (df : Forward u)
    (found : answer = some (y, rest)) (less : rest.length ≤ bs.length)
    (since : Since H [] S (cost w bs rest) m heap)
    (feed : StreamAt (user p) H a b size rest heap) (ok : good y u heap) :
    Leads p lib ⟨x, u, g, heap, fs⟩ (Parsed H w ⟨pc, r, f, m, fs⟩ a b size S bs answer good) :=
  .done (.inl ⟨y, rest, found, less, ⟨at_, top, kept, rfl, df⟩, since, feed, ok⟩)

/-- Call a reader. The second term is the claim for a failure. The names are
those of the value, the remaining bytes, the new registers, the new memory,
then of the decoder's answer, the number of remaining bytes, the fact that only
writable bytes changed, the bound on the changes, the stream and the result. -/
syntax "x_read " term " or " term " with " ident ident ident ident ident ident ident ident ident
  rcasesPat : tactic

macro_rules
  | `(tactic| x_read $spec or $bad with $x $rest $q $heap $found $less $same $since $feed
      $out) => `(tactic|
    (refine leads_parsed (by apply $spec <;> x_side) (by assumption) $bad ?_
     intro $x $rest $q flags $heap $found $less top kept forward $since $feed out frozen
     have $same := frozen
     try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc, BitVec.add_zero]
       at top $since:ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     revert out
     rintro $out:rcasesPat))

end BtcLean.Impl.ISA.X86.Parse
