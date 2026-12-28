import BtcLean.Impl.ISA.RV64.Chain.Tip.StreamAt
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.RV64.Chain.Step.VerdictAt
import BtcLean.Impl.ISA.X86.Chain.Tip.TipStep

/-!
  # What the error message of `ConnectTip` needs from other functions on x86-64

  If a block does not fit, `ConnectTip` writes a line with the hash of the block and the reason to
  the log. The fields are claims about functions of the binary, so each of them needs a proof. The
  last call takes four of its arguments on the stack, so it has less stack left than the others.

  Checked claims:
  * `LogCalls` states the assumptions. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The list at `a` has the three values for the message: the name of the function, the string at
`s` and the string at `t`. Next to each value are the functions that print it and that change it
to a number. -/
def LogValues (a s t : Word) (m : Memory) : Prop :=
  readLE m a 8 = 12678173#64 ∧ readLE m (a + 8#64) 8 = 4356576#64 ∧
    readLE m (a + 16#64) 8 = 806888#64 ∧ readLE m (a + 24#64) 8 = s ∧
      readLE m (a + 32#64) 8 = 1495472#64 ∧ readLE m (a + 40#64) 8 = 371385#64 ∧
        readLE m (a + 48#64) 8 = t ∧ readLE m (a + 56#64) 8 = 1495472#64 ∧
          readLE m (a + 64#64) 8 = 371385#64

/-- The functions for the message. The code is in the memory `m0`, and no call costs more than `c`
units of the room. The data of the language of the program are at `lang`. -/
structure LogCalls (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (lang fs : Word) (m0 : Memory) (c : Nat) : Prop where
  /-- `uint256::ToString` writes a hash as a string. -/
  texts : ∀ {f i V R r g m a h}, TipReady p H C K m0 c f i V R [(h, 32), (a, 32)] r m →
    Owned (reads p) (writes p) 8 (h, 32) → Owned (reads p) (writes p) 8 (a, 32) → r 7 = a →
      r 6 = h → TipDoes p lib H C K c f i V R [(h, 32), (a, 32)] 8620624#64 r g m fs
        fun _ E heap => ∃ n bs, E = (h, 32) :: (a, 32) :: bs ∧ StringAt (user p) H a n bs heap ∧
          E.Pairwise Apart
  /-- `ValidationState::ToString` writes a verdict as a string. -/
  reasons : ∀ {f i V R r g m a ts mode code}, TipReady p H C K m0 c f i V R
      ((a, 32) :: verdictParts T.verdict ts) r m → Owned (reads p) (writes p) 8 (a, 32) →
    VerdictAt (user p) H T.verdict mode code ts m → r 7 = a → r 6 = T.verdict →
      TipDoes p lib H C K c f i V R ((a, 32) :: verdictParts T.verdict ts) 2100016#64 r g m fs
        fun _ E heap => ∃ n bs us, E = ((a, 32) :: bs) ++ verdictParts T.verdict us ∧
          StringAt (user p) H a n bs heap ∧ VerdictAt (user p) H T.verdict mode code us heap ∧
            E.Pairwise Apart
  /-- The function that takes the lock of the logger. -/
  takes : ∀ {f i V R r g m}, TipReady p H C K m0 c f i V R [] r m → r 7 = T.logger →
    TipDoes p lib H C K c f i V R [] 368672#64 r g m fs
      (Again [] fun q => (q 0).setWidth 32 = 0#32)
  /-- The function that releases this lock. -/
  leaves : ∀ {f i V R r g m}, TipReady p H C K m0 c f i V R [] r m → r 7 = T.logger →
    TipDoes p lib H C K c f i V R [] 366592#64 r g m fs (Again [])
  /-- The program may read the fields of the logger that tell whether there is a log. -/
  fields : ∀ {f i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m →
    Shown (reads p) 1 (T.logger + 72#64, 1) ∧ Shown (reads p) 8 (T.logger + 176#64, 8) ∧
      Shown (reads p) 1 (T.logger + 200#64, 2)
  /-- The constructor of a stream. -/
  streams : ∀ {f i V R r g m s}, TipReady p H C K m0 c f i V R [(s, 376)] r m →
    Owned (reads p) (writes p) 8 (s, 376) → r 7 = s →
      TipDoes p lib H C K c f i V R [(s, 376)] 12035712#64 r g m fs fun _ E heap =>
        ∃ bs, E = (s, 376) :: bs ∧ StreamAt (user p) H lang s bs heap
  /-- The function that writes the message into a stream. -/
  prints : ∀ {f i V R r g m l s a b n k bs cs ds}, TipReady p H C K m0 c f i V R
      ((l, 72) :: ((s, 376) :: bs ++ ((a, 32) :: cs ++ (b, 32) :: ds))) r m →
    Owned (reads p) (writes p) 8 (l, 72) → Owned (reads p) (writes p) 8 (s, 376) →
      Owned (reads p) (writes p) 8 (a, 32) → Owned (reads p) (writes p) 8 (b, 32) →
        LogValues l a b m → StreamAt (user p) H lang s bs m → StringAt (user p) H a n cs m →
          StringAt (user p) H b k ds m → r 7 = s → r 6 = 12670176#64 → r 2 = l → r 1 = 3#64 →
            TipDoes p lib H C K c f i V R
              ((l, 72) :: ((s, 376) :: bs ++ ((a, 32) :: cs ++ (b, 32) :: ds))) 1490976#64 r g m
              fs fun _ E heap => ∃ bs',
                E = (l, 72) :: ((s, 376) :: bs' ++ ((a, 32) :: cs ++ (b, 32) :: ds)) ∧
                  StreamAt (user p) H lang s bs' heap ∧ StringAt (user p) H a n cs heap ∧
                    StringAt (user p) H b k ds heap ∧ E.Pairwise Apart
  /-- `str` returns a copy of the string of the stream. -/
  copies : ∀ {f i V R r g m a s bs}, TipReady p H C K m0 c f i V R ((a, 32) :: (s, 376) :: bs)
      r m → Owned (reads p) (writes p) 8 (a, 32) → Owned (reads p) (writes p) 8 (s, 376) →
    StreamAt (user p) H lang s bs m → r 7 = a → r 6 = s + 8#64 →
      TipDoes p lib H C K c f i V R ((a, 32) :: (s, 376) :: bs) 12283904#64 r g m fs
        fun _ E heap => ∃ n cs, E = ((a, 32) :: cs) ++ (s, 376) :: bs ∧
          StringAt (user p) H a n cs heap ∧ StreamAt (user p) H lang s bs heap ∧ E.Pairwise Apart
  /-- The destructor of the class `std::locale`. The object of this class at `a` is a part of the
  stream. -/
  drops : ∀ {f i V R r g m a s}, TipReady p H C K m0 c f i V R [(s, 376)] r m →
    Owned (reads p) (writes p) 8 (s, 376) → Part (a, 8) (s, 376) → readLE m a 8 = lang →
      r 7 = a → TipDoes p lib H C K c f i V R [(s, 376)] 11546416#64 r g m fs fun _ E heap =>
        E = [(s, 376)] ∧ Copy m heap s s 376
  /-- The destructor of the class `std::ios_base`. -/
  ends : ∀ {f i V R r g m a s}, TipReady p H C K m0 c f i V R [(s, 376)] r m →
    Owned (reads p) (writes p) 8 (s, 376) → Part (a, 216) (s, 376) → IosAt lang a m → r 7 = a →
      TipDoes p lib H C K c f i V R [(s, 376)] 11876448#64 r g m fs (Again [(s, 376)])
  /-- The assignment moves a string into an empty string. -/
  moves : ∀ {f i V R r g m a b n bs}, TipReady p H C K m0 c f i V R ((a, 32) :: (b, 32) :: bs)
      r m → Owned (reads p) (writes p) 8 (a, 32) → Owned (reads p) (writes p) 8 (b, 32) →
    StringAt (user p) H a 0 [] m → StringAt (user p) H b n bs m → r 7 = a → r 6 = b →
      TipDoes p lib H C K c f i V R ((a, 32) :: (b, 32) :: bs) 4115504#64 r g m fs
        fun _ E heap => ∃ k cs ds, E = ((a, 32) :: cs) ++ (b, 32) :: ds ∧
          StringAt (user p) H a n cs heap ∧ StringAt (user p) H b k ds heap ∧ E.Pairwise Apart
  /-- `LogPrintStr` writes the string at `a` to the log. The caller passes the address and the
  length of the text, the name of the function and the line. On the stack it passes the name of
  the file, the category and the level. -/
  writes : ∀ {f i V R r g m a n bs}, CallReady p H (C.at f) K m0 c 1044448 i V R
      ((a, 32) :: bs) r m → Owned (reads p) (writes p) 8 (a, 32) → StringAt (user p) H a n bs m →
    r 7 = T.logger → r 6 = readLE m (a + 8#64) 8 → r 2 = readLE m a 8 → r 1 = 10#64 →
      r 8 = 12678173#64 → r 9 = 3174#64 → Shown (reads p) 8 (r 4 + 8#64, 32) →
        readLE m (r 4 + 8#64) 8 = 14#64 → readLE m (r 4 + 16#64) 8 = 12675033#64 →
          readLE m (r 4 + 24#64) 8 = 18446744073709551615#64 → readLE m (r 4 + 32#64) 8 = 4#64 →
            Performs p lib H (C.at f) K c 1044448 V R ((a, 32) :: bs) 8229584#64 r g m fs
              fun _ i' V' _ E heap => i' = i ∧ Calm K V V' ∧ E = (a, 32) :: bs ∧
                StringAt (user p) H a n bs heap ∧ E.Pairwise Apart

end BtcLean.Impl.ISA.X86.Chain
