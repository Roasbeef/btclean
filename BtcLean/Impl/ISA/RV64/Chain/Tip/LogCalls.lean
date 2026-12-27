import BtcLean.Impl.ISA.RV64.Chain.Step.VerdictAt
import BtcLean.Impl.ISA.RV64.Chain.Tip.StreamAt
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipStep

/-!
  # What the error message of `ConnectTip` needs from other functions

  If a block does not fit, `ConnectTip` writes a line with the hash of the block and the reason to
  the log. The fields are claims about functions of the binary, so each of them needs a proof.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}

/-- The list at `a` has the three values for the message: the name of the function, the string at
`s` and the string at `t`. Next to each value are the functions that print it and that change it
to a number. -/
def LogValues (a s t : Word) (m : Memory) : Prop :=
  readLE m a 8 = 9679728#64 ∧ readLE m (a + 8#64) 8 = 3107734#64 ∧
    readLE m (a + 16#64) 8 = 414150#64 ∧ readLE m (a + 24#64) 8 = s ∧
      readLE m (a + 32#64) 8 = 600766#64 ∧ readLE m (a + 40#64) 8 = 399240#64 ∧
        readLE m (a + 48#64) 8 = t ∧ readLE m (a + 56#64) 8 = 600766#64 ∧
          readLE m (a + 64#64) 8 = 399240#64

/-- The functions for the message. The code is in the memory `m0`, and no call costs more than `c`
units of the room. The data of the language of the program are at `lang`. -/
structure LogCalls (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (lang : Word) (m0 : Memory) (c : Nat) : Prop where
  /-- `uint256::ToString` writes a hash as a string. -/
  texts : ∀ {f i V R r m a h}, TipReady p H C K m0 c f i V R [(h, 32), (a, 32)] r m →
    Owned p.readable p.writable 8 (h, 32) → Owned p.readable p.writable 8 (a, 32) → r 10 = a →
      r 11 = h → TipDoes p lib H C K c f i V R [(h, 32), (a, 32)] 6639520#64 r m fun _ E heap =>
        ∃ n bs, E = (h, 32) :: (a, 32) :: bs ∧ StringAt p H a n bs heap ∧ E.Pairwise Apart
  /-- `ValidationState::ToString` writes a verdict as a string. -/
  reasons : ∀ {f i V R r m a ts mode code}, TipReady p H C K m0 c f i V R
      ((a, 32) :: verdictParts T.verdict ts) r m → Owned p.readable p.writable 8 (a, 32) →
    VerdictAt p H T.verdict mode code ts m → r 10 = a → r 11 = T.verdict →
      TipDoes p lib H C K c f i V R ((a, 32) :: verdictParts T.verdict ts) 1128718#64 r m
        fun _ E heap => ∃ n bs us, E = ((a, 32) :: bs) ++ verdictParts T.verdict us ∧
          StringAt p H a n bs heap ∧ VerdictAt p H T.verdict mode code us heap ∧ E.Pairwise Apart
  /-- The function that takes the lock of the logger. -/
  takes : ∃ pc : Word, pc.toNat % 2 = 0 ∧ Given p 8 (13656552#64, 8) ∧
    readLE m0 13656552#64 8 = pc ∧ ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m →
      r 10 = T.logger → TipDoes p lib H C K c f i V R [] pc r m (Again [] fun q => q 10 = 0#64)
  /-- The function that releases this lock. -/
  leaves : ∃ pc : Word, pc.toNat % 2 = 0 ∧ Given p 8 (13653352#64, 8) ∧
    readLE m0 13653352#64 8 = pc ∧ ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m →
      r 10 = T.logger → TipDoes p lib H C K c f i V R [] pc r m (Again [])
  /-- The program may read the fields of the logger that tell whether there is a log. -/
  fields : ∀ {f i V R Q m}, FullNode p H (C.at f) K i V R Q m →
    Shown p.readable 1 (T.logger + 72#64, 1) ∧ Shown p.readable 8 (T.logger + 176#64, 8) ∧
      Shown p.readable 1 (T.logger + 200#64, 2)
  /-- The constructor of a stream. -/
  streams : ∀ {f i V R r m s}, TipReady p H C K m0 c f i V R [(s, 376)] r m →
    Owned p.readable p.writable 8 (s, 376) → r 10 = s →
      TipDoes p lib H C K c f i V R [(s, 376)] 9117476#64 r m fun _ E heap =>
        ∃ bs, E = (s, 376) :: bs ∧ StreamAt p H lang s bs heap
  /-- The function that writes the message into a stream. -/
  prints : ∀ {f i V R r m l s a b n k bs cs ds}, TipReady p H C K m0 c f i V R
      ((l, 72) :: ((s, 376) :: bs ++ ((a, 32) :: cs ++ (b, 32) :: ds))) r m →
    Owned p.readable p.writable 8 (l, 72) → Owned p.readable p.writable 8 (s, 376) →
      Owned p.readable p.writable 8 (a, 32) → Owned p.readable p.writable 8 (b, 32) →
        LogValues l a b m → StreamAt p H lang s bs m → StringAt p H a n cs m →
          StringAt p H b k ds m → r 10 = s → r 11 = 9679808#64 → r 12 = l → r 13 = 3#64 →
            TipDoes p lib H C K c f i V R
              ((l, 72) :: ((s, 376) :: bs ++ ((a, 32) :: cs ++ (b, 32) :: ds))) 597784#64 r m
              fun _ E heap => ∃ bs',
                E = (l, 72) :: ((s, 376) :: bs' ++ ((a, 32) :: cs ++ (b, 32) :: ds)) ∧
                  StreamAt p H lang s bs' heap ∧ StringAt p H a n cs heap ∧
                    StringAt p H b k ds heap ∧ E.Pairwise Apart
  /-- `str` returns a copy of the string of the stream. -/
  copies : ∀ {f i V R r m a s bs}, TipReady p H C K m0 c f i V R ((a, 32) :: (s, 376) :: bs) r m →
    Owned p.readable p.writable 8 (a, 32) → Owned p.readable p.writable 8 (s, 376) →
      StreamAt p H lang s bs m → r 10 = a → r 11 = s + 8#64 →
        TipDoes p lib H C K c f i V R ((a, 32) :: (s, 376) :: bs) 9293052#64 r m fun _ E heap =>
          ∃ n cs, E = ((a, 32) :: cs) ++ (s, 376) :: bs ∧ StringAt p H a n cs heap ∧
            StreamAt p H lang s bs heap ∧ E.Pairwise Apart
  /-- The destructor of the class `std::locale`. The object of this class at `a` is a part of the
  stream. -/
  drops : ∀ {f i V R r m a s}, TipReady p H C K m0 c f i V R [(s, 376)] r m →
    Owned p.readable p.writable 8 (s, 376) → Part (a, 8) (s, 376) → readLE m a 8 = lang →
      r 10 = a → TipDoes p lib H C K c f i V R [(s, 376)] 8762330#64 r m fun _ E heap =>
        E = [(s, 376)] ∧ Copy m heap s s 376
  /-- The destructor of the class `std::ios_base`. -/
  ends : ∀ {f i V R r m a s}, TipReady p H C K m0 c f i V R [(s, 376)] r m →
    Owned p.readable p.writable 8 (s, 376) → Part (a, 216) (s, 376) → IosAt lang a m → r 10 = a →
      TipDoes p lib H C K c f i V R [(s, 376)] 9003264#64 r m (Again [(s, 376)])
  /-- The assignment moves a string into an empty string. -/
  moves : ∀ {f i V R r m a b n bs}, TipReady p H C K m0 c f i V R ((a, 32) :: (b, 32) :: bs) r m →
    Owned p.readable p.writable 8 (a, 32) → Owned p.readable p.writable 8 (b, 32) →
      StringAt p H a 0 [] m → StringAt p H b n bs m → r 10 = a → r 11 = b →
        TipDoes p lib H C K c f i V R ((a, 32) :: (b, 32) :: bs) 2894842#64 r m fun _ E heap =>
          ∃ k cs ds, E = ((a, 32) :: cs) ++ (b, 32) :: ds ∧ StringAt p H a n cs heap ∧
            StringAt p H b k ds heap ∧ E.Pairwise Apart
  /-- `LogPrintStr` writes the string at `a` to the log. The caller passes the address and the
  length of the text, the name of the function, the name of the file, and the line. On the stack it
  passes the category and the level. -/
  writes : ∀ {f i V R r m a n bs}, TipReady p H C K m0 c f i V R ((r 2, 16) :: (a, 32) :: bs) r m →
    Owned p.readable p.writable 8 (r 2, 16) → Owned p.readable p.writable 8 (a, 32) →
      StringAt p H a n bs m → r 10 = T.logger → r 11 = readLE m (a + 8#64) 8 →
        r 12 = readLE m a 8 → r 13 = 10#64 → r 14 = 9679728#64 → r 15 = 14#64 →
          r 16 = 9661104#64 → r 17 = 3174#64 → readLE m (r 2) 8 = 18446744073709551615#64 →
            readLE m (r 2 + 8#64) 8 = 4#64 →
              TipDoes p lib H C K c f i V R ((r 2, 16) :: (a, 32) :: bs) 6348222#64 r m
                fun _ E heap => E = (r 2, 16) :: (a, 32) :: bs ∧ StringAt p H a n bs heap ∧
                  E.Pairwise Apart

end BtcLean.Impl.ISA.RV64.Chain
